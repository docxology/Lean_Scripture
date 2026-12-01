"""SBLGNT apparatus → Lean data module (John) and NT-wide agreement statistics.

Input is ``data/corpus/shards/sblgnt_apparatus.jsonl`` (written by
``scripts/corpora.py build`` from the pinned LogosBible/SBLGNT apparatus).  Every
variation unit has a lemma (reading 0, the SBLGNT text) and variant readings
1, 2, …; each comparison edition is assigned the reading it prints.

Citation conventions, verified over all 6,934 units by :func:`conventions`:

* WH, Treg, NA28 and RP are cited in every unit (RP twice in exactly one unit,
  John 7:52, where it both changes a word and adds 7:53–8:11; its first reading
  is used);
* NIV is cited in 235 units and never on the NA28 reading; NA27 is cited in 34
  units, all in the Catholic Letters, never on the NA28 reading.  An uncited NIV
  or NA27 is therefore resolved to the NA28 reading.  The rule is the one the
  SBLGNT introduction states for the NA28 revision of the apparatus (NIV and
  NA27 are cited only where they differ from NA28; ebible.org's copy of the
  introduction and Logos, "Updates to the SBLGNT Apparatus").  The upstream
  repository does not include that introduction, so the rule is also checked
  against the data (:func:`conventions`); NIV statistics are reported with the
  rule named, and the kernel theorems use only the four always-cited editions
  plus explicitly cited NIV readings.

Agreement is counted over *apparatus units*, i.e. places where at least one
edition differs from SBLGNT, not over the whole text.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
APPARATUS = ROOT / "data" / "corpus" / "shards" / "sblgnt_apparatus.jsonl"
SOURCES = ROOT / "data" / "upstream" / "sources.yaml"
LEAN_OUT = ROOT / "lean" / "Scripture" / "Biblical" / "Generated" / "ApparatusJohn.lean"
STATS_OUT = ROOT / "data" / "stats" / "apparatus.json"

NT = ["Matt", "Mark", "Luke", "John", "Acts", "Rom", "1Cor", "2Cor", "Gal", "Eph", "Phil", "Col",
      "1Thess", "2Thess", "1Tim", "2Tim", "Titus", "Phlm", "Heb", "Jas", "1Pet", "2Pet", "1John",
      "2John", "3John", "Jude", "Rev"]
CORE = ["WH", "Treg", "NA28", "RP"]
#: Editions cited only where they depart from NA28; uncited ⇒ NA28 reading.
IMPLICIT = ["NIV", "NA27"]
EDITIONS = ["WH", "Treg", "NIV", "NA28", "RP"]
LEAN_FIELDS = {"WH": "wh", "Treg": "treg", "NA28": "na28", "RP": "rp"}


def load(path: Path = APPARATUS) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def readings(unit: dict) -> list[dict]:
    """Reading 0 is the lemma; reading k ≥ 1 is the k-th variant."""
    lemma = {"reading": unit["lemma"], "editions": unit["lemma_editions"],
             "witnesses": unit.get("lemma_witnesses", []), "flags": unit.get("lemma_flags", [])}
    return [lemma, *unit["variants"]]


def _sigla(r: dict) -> list[str]:
    return r["editions"] + r.get("witnesses", [])


def cited(unit: dict, edition: str) -> int | None:
    """Index of the first reading citing ``edition`` (``None`` if not cited)."""
    for i, r in enumerate(readings(unit)):
        if edition in _sigla(r):
            return i
    return None


def resolved(unit: dict, edition: str) -> int:
    """The reading an edition prints, applying the NA28 rule to NIV and NA27."""
    i = cited(unit, edition)
    if i is not None:
        return i
    if edition in IMPLICIT:
        return resolved(unit, "NA28")
    raise ValueError(f"{edition} not cited at {locus(unit)}")


def locus(unit: dict) -> str:
    return f"{unit['book']} {unit['chapter']}:{unit['verse']}#{unit['index']}"


def conventions(units: list[dict]) -> dict:
    """Check the citation conventions the resolution rule depends on."""
    multi, missing = [], []
    for u in units:
        for e in CORE:
            n = sum(_sigla(r).count(e) for r in readings(u))
            if n == 0:
                missing.append(f"{locus(u)} {e}")
            elif n > 1:
                multi.append(f"{locus(u)} {e}")
    implicit = {}
    for e in IMPLICIT:
        cites = [u for u in units if cited(u, e) is not None]
        implicit[e] = {
            "cited_units": len(cites),
            "with_na28": sum(1 for u in cites if cited(u, e) == cited(u, "NA28")),
            "books": sorted({u["book"] for u in cites}, key=NT.index),
        }
    return {"core_missing": missing, "core_multiple": multi, "implicit": implicit,
            "editor_only_units": sum(1 for u in units if not u["lemma_editions"])}


def book_stats(units: list[dict]) -> dict:
    out = {}
    for book in NT:
        us = [u for u in units if u["book"] == book]
        out[book] = {"units": len(us),
                     "agree": {e: sum(1 for u in us if resolved(u, e) == 0) for e in EDITIONS},
                     "niv_cited": sum(1 for u in us if cited(u, "NIV") is not None)}
    return out


def pairwise(units: list[dict], eds: list[str]) -> dict:
    """Units at which two editions print the same reading (``SBLGNT`` = reading 0)."""
    def at(u: dict, e: str) -> int:
        return 0 if e == "SBLGNT" else resolved(u, e)
    return {a: {b: sum(1 for u in units if at(u, a) == at(u, b)) for b in eds} for a in eds}


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _sblgnt_commit() -> str:
    import yaml
    spec = yaml.safe_load(SOURCES.read_text(encoding="utf-8"))
    return next(s["commit"] for s in spec["shards"] if s["name"] == "sblgnt")


def stats(units: list[dict], source: Path = APPARATUS) -> dict:
    books = book_stats(units)
    eds = ["SBLGNT", *EDITIONS]
    total = len(units)
    agree = {e: sum(b["agree"][e] for b in books.values()) for e in EDITIONS}
    return {
        "schema": "lean-scripture-apparatus-v1",
        "source": {"repo": "LogosBible/SBLGNT", "commit": _sblgnt_commit(),
                   "jsonl_sha256": _sha256(source)},
        "rule": "NIV and NA27 are cited only where they depart from NA28; uncited => NA28 reading",
        "rule_source": ("SBLGNT introduction, NA28 revision of the apparatus (sblgnt.com/about/introduction; "
                        "ebible.org grcsbl introduction) and Logos, 'Updates to the SBLGNT Apparatus'; "
                        "not included in the LogosBible/SBLGNT repository; consistent with the data "
                        "(see conventions)"),
        "conventions": conventions(units),
        "units": total,
        "agree_with_sblgnt": agree,
        "agree_rate": {e: round(agree[e] / total, 4) for e in EDITIONS},
        "agree_percent": {e: round(100 * agree[e] / total, 1) for e in EDITIONS},
        "pairwise": pairwise(units, eds),
        "books": books,
        "book_order": NT,
        "alone": {e: sum(1 for u in units if core_alone(u, e)) for e in CORE},
        "john": {"units": books["John"]["units"], "pairwise": pairwise([u for u in units if u["book"] == "John"], eds)},
    }


def _lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def _lean_unit(u: dict) -> str:
    f = {k: resolved(u, e) for e, k in LEAN_FIELDS.items()}
    niv = cited(u, "NIV")
    niv_s = "none" if niv is None else f"some {niv}"
    variants = ", ".join(_lean_str(r["reading"]) for r in u["variants"])
    return (f"  ⟨{u['chapter']}, {u['verse']}, {u['index']}, {f['wh']}, {f['treg']}, {f['na28']}, {f['rp']}, "
            f"{niv_s}, {_lean_str(u['lemma'])}, [{variants}]⟩")


def john_facts(units: list[dict]) -> dict:
    """The numbers the generated Lean theorems assert (computed here, re-checked by the kernel)."""
    john = [u for u in units if u["book"] == "John"]
    core = {e: [resolved(u, e) for u in john] for e in CORE}
    niv = [u for u in john if cited(u, "NIV") is not None]

    def agree(e: str) -> int:
        return sum(1 for x in core[e] if x == 0)

    def pair(a: str, b: str) -> int:
        return sum(1 for x, y in zip(core[a], core[b], strict=True) if x == y)

    pa = next(i for i, u in enumerate(john) if u["chapter"] == 7 and u["verse"] == 52
              and any(r["reading"].startswith("+ 7:53–8:11") for r in u["variants"]))
    return {
        "units": len(john),
        "agree": {e: agree(e) for e in CORE},
        "pairs": {(a, b): pair(a, b) for i, a in enumerate(CORE) for b in CORE[i + 1:]},
        "editor_only": sum(1 for u in john if all(resolved(u, e) != 0 for e in CORE)),
        "rp_alone": sum(1 for u in john if core_alone(u, "RP")),
        "niv_cited": len(niv),
        "niv_agree": sum(1 for u in niv if cited(u, "NIV") == 0),
        "pa_index": pa,
        "pa_lemma": john[pa]["lemma"],
        "pa_first": john[pa]["variants"][0]["reading"],
        "pa_variants": len(john[pa]["variants"]),
    }


def core_alone(u: dict, e: str) -> bool:
    """``e`` is the only core edition departing from SBLGNT."""
    return resolved(u, e) != 0 and all(resolved(u, o) == 0 for o in CORE if o != e)


def lean_module(units: list[dict]) -> str:
    john = [u for u in units if u["book"] == "John"]
    j = john_facts(units)
    pair_thms = "\n".join(
        f"theorem pair_{LEAN_FIELDS[a]}_{LEAN_FIELDS[b]} : pairCount VU.{LEAN_FIELDS[a]} VU.{LEAN_FIELDS[b]} = {n} := by decide +kernel"
        for (a, b), n in j["pairs"].items())
    body = ",\n".join(_lean_unit(u) for u in john)
    return f'''import Scripture.Biblical.Apparatus

/-!
# Layer 2 — SBLGNT apparatus of John (generated)

**Generated** by `scripts/apparatus_gen.py` from
`data/corpus/shards/sblgnt_apparatus.jsonl` (LogosBible/SBLGNT, CC BY 4.0,
pinned in `data/upstream/sources.yaml`).  Do not edit by hand; CI regenerates
and diffs it.

Every variation unit of the Gospel of John is a row: reading `0` is the SBLGNT
lemma and reading `k ≥ 1` the `k`-th variant; `wh`, `treg`, `na28`, `rp` are
the readings printed by Westcott–Hort, Tregelles, NA28 and Robinson–Pierpont
(each is cited at every unit), and `niv` is the NIV reading where the apparatus
cites it.  NIV is cited only where it departs from NA28 (`niv_never_na28`), so
`nivOf` resolves an uncited NIV to the NA28 reading.

The theorems are counts the kernel recomputes from the rows: agreement of each
edition with SBLGNT, pairwise agreement, units where no edition supports the
SBLGNT text (the editor's own readings), and the Pericope Adulterae unit, tied
to the witness-level model in `Scripture.Biblical.Apparatus`.  Counts are over
apparatus units (places where some edition differs), not over the whole text.

Layer: **L2**.
-/

namespace Scripture.Biblical.Generated.ApparatusJohn

/-- One variation unit of John. -/
structure VU where
  ch : Nat
  vs : Nat
  ix : Nat
  wh : Nat
  treg : Nat
  na28 : Nat
  rp : Nat
  niv : Option Nat
  lemma : String
  variants : List String
  deriving Repr

/-- All {j["units"]} variation units of John, in canonical order. -/
def units : List VU := [
{body}]

/-- The NIV reading, resolved to NA28 where NIV is not cited. -/
def VU.nivOf (u : VU) : Nat := u.niv.getD u.na28

def agreeCount (f : VU → Nat) : Nat := (units.filter fun u => f u == 0).length
def pairCount (f g : VU → Nat) : Nat := (units.filter fun u => f u == g u).length

/-- Lexicographic locus key. -/
def key (u : VU) : Nat := (u.ch * 100 + u.vs) * 100 + u.ix

def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

theorem units_count : units.length = {j["units"]} := by decide +kernel

/-- Rows are strictly ordered by locus: no unit is listed twice. -/
theorem loci_increasing : increasing (units.map key) = true := by decide +kernel

/-- Every reading index points at an existing reading. -/
theorem indices_in_range :
    units.all (fun u => [u.wh, u.treg, u.na28, u.rp, u.nivOf].all (· ≤ u.variants.length)) = true := by
  decide +kernel

theorem agree_wh : agreeCount VU.wh = {j["agree"]["WH"]} := by decide +kernel
theorem agree_treg : agreeCount VU.treg = {j["agree"]["Treg"]} := by decide +kernel
theorem agree_na28 : agreeCount VU.na28 = {j["agree"]["NA28"]} := by decide +kernel
theorem agree_rp : agreeCount VU.rp = {j["agree"]["RP"]} := by decide +kernel

{pair_thms}

/-- Units where none of the four editions prints the SBLGNT reading. -/
theorem editor_only :
    (units.filter fun u => u.wh != 0 && u.treg != 0 && u.na28 != 0 && u.rp != 0).length
      = {j["editor_only"]} := by decide +kernel

/-- Units where Robinson–Pierpont alone departs from SBLGNT. -/
theorem rp_alone :
    (units.filter fun u => u.rp != 0 && u.wh == 0 && u.treg == 0 && u.na28 == 0).length
      = {j["rp_alone"]} := by decide +kernel

/-- NIV is cited at {j["niv_cited"]} units, never on the NA28 reading; it sides with SBLGNT at {j["niv_agree"]}. -/
theorem niv_never_na28 :
    (units.filter fun u => u.niv.isSome).length = {j["niv_cited"]} ∧
    units.all (fun u => u.niv != some u.na28) = true ∧
    (units.filter fun u => u.niv == some 0).length = {j["niv_agree"]} := by decide +kernel

/-- John 7:52: the unit whose second variant (RP only) adds the Pericope
Adulterae (7:53–8:11); WH, Treg and NA28 side with the lemma, RP with the first
variant.  At witness level the Byzantine majority text 𝔐 — RP's base — attests
the pericope (`pericopeAdulterae`).  The long addition itself is not compared
in the kernel (string decoding of a 1.5 kB literal exhausts memory). -/
theorem pericope_unit :
    (units[{j["pa_index"]}]?.map fun u => [u.ch, u.vs, u.wh, u.treg, u.na28, u.rp, u.variants.length]) =
      some [7, 52, 0, 0, 0, 1, {j["pa_variants"]}] ∧
    (units[{j["pa_index"]}]?.map fun u => (u.lemma, u.variants.head?)) =
      some ({_lean_str(j["pa_lemma"])}, some {_lean_str(j["pa_first"])}) ∧
    (Scripture.Biblical.Apparatus.pericopeAdulterae Scripture.Biblical.Apparatus.majority).attests
      = true := by decide +kernel

end Scripture.Biblical.Generated.ApparatusJohn
'''


def write_all(units: list[dict], lean_out: Path = LEAN_OUT, stats_out: Path = STATS_OUT) -> dict[Path, str]:
    return {lean_out: lean_module(units),
            stats_out: json.dumps(stats(units), indent=2, sort_keys=True, ensure_ascii=False) + "\n"}


def _show(p: Path) -> str:
    return p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else str(p)


def main(argv: list[str], lean_out: Path = LEAN_OUT, stats_out: Path = STATS_OUT) -> int:
    outputs = write_all(load(), lean_out, stats_out)
    if "--check" in argv:
        drift = [_show(p) for p, text in outputs.items()
                 if not p.exists() or p.read_text(encoding="utf-8") != text]
        print("apparatus outputs up to date" if not drift else "drift: " + ", ".join(drift))
        return 1 if drift else 0
    for p, text in outputs.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        print(f"wrote {_show(p)}")
    return 0

"""Publication figures drawn from the Lean exports (``data/stats/``).

Every figure is computed from data the Lean side printed — declaration
statistics (``Reports/Stats.lean``) or evaluations of the formal definitions
(``Reports/Export.lean``) — so the pictures and the theorems share one source.

Colour follows the validated reference palette (categorical slots in fixed
order; one-hue sequential ramp; recessive ink and grid).  Light categorical
slots fall below 3:1 contrast on white, so every figure carries direct labels or
a legend: colour never carries identity alone.
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch, Rectangle  # noqa: E402

from premises import IMPORT_RE, module_of, registry_from_lean  # noqa: E402

SERIES = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
SEQ = ["#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]
SURFACE, INK, INK2, GRID, NEUTRAL = "#ffffff", "#191919", "#666666", "#e6e6e6", "#efefef"
LAYER_NAMES = ["L0 corpora", "L1 grammars", "L2 transmission", "L3 law", "L4 doctrine"]
DPI = 200

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9, "axes.edgecolor": INK2, "axes.labelcolor": INK,
    "xtick.color": INK2, "ytick.color": INK2, "axes.titlesize": 10, "axes.titleweight": "bold",
    "axes.spines.top": False, "axes.spines.right": False, "figure.facecolor": SURFACE,
    "axes.facecolor": SURFACE, "savefig.facecolor": SURFACE, "text.color": INK,
})


def label_ink(fill: str) -> str:
    """White label on a categorical fill, near-black on yellow."""
    return "#0b0b0b" if fill.lower() in ("#f2a600", "#fbb315", "#cce3fd", "#9dc8f7") else "#ffffff"


def _save(fig, out: Path) -> Path:
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=DPI, bbox_inches="tight", metadata={"Software": None})
    plt.close(fig)
    return out


def _grid(ax, axis: str = "y") -> None:
    ax.grid(axis=axis, color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)


# ---------------------------------------------------------------- architecture

def module_graph(lean_root: Path) -> tuple[dict[str, int], list[tuple[str, str]]]:
    """Registered modules with layers, and Scripture-internal import edges."""
    reg = registry_from_lean((lean_root / "Scripture/Audit/Layers.lean").read_text(encoding="utf-8"))
    edges = []
    for path in sorted((lean_root / "Scripture").rglob("*.lean")):
        mod = module_of(path, lean_root)
        if mod not in reg.layers:
            continue
        for imp in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            if imp in reg.layers:
                edges.append((imp, mod))
    return reg.layers, edges


def short(mod: str) -> str:
    return mod.removeprefix("Scripture.").replace("Core.", "Core·").replace("Biblical.Theology.", "Theology.")


def fig_architecture(lean_root: Path, summary: dict, out: Path) -> Path:
    layers, edges = module_graph(lean_root)
    theorems = defaultdict(int)
    for row in summary.get("_decls", []):
        if row["kind"] == "theorem":
            theorems[row["module"]] += 1
    cols: dict[int, list[str]] = defaultdict(list)
    for mod, layer in layers.items():
        cols[layer].append(mod)
    pos = {}
    height = max(len(v) for v in cols.values())
    for layer, mods in cols.items():
        mods.sort(key=lambda m: (not m.startswith("Scripture.Core"), m))
        offset = (height - len(mods)) / 2
        for i, m in enumerate(mods):
            pos[m] = (layer * 3.2, height - (offset + i))
    fig, ax = plt.subplots(figsize=(11, 7.2))
    for a, b in edges:
        (x1, y1), (x2, y2) = pos[a], pos[b]
        if x1 == x2:  # same layer: arc on the left of the column, away from the labels
            rad = -0.35 if y2 < y1 else 0.35
            ax.annotate("", xy=(x2 - 0.12, y2), xytext=(x1 - 0.12, y1),
                        arrowprops=dict(arrowstyle="-", color="#b8b8b8", lw=0.6,
                                        connectionstyle=f"arc3,rad={rad}"))
        else:
            ax.annotate("", xy=(x2 - 0.12, y2), xytext=(x1 + 0.12, y1),
                        arrowprops=dict(arrowstyle="-", color="#b8b8b8", lw=0.6))
    for mod, (x, y) in pos.items():
        layer = layers[mod]
        size = 30 + 9 * theorems.get(mod, 0)
        ax.scatter([x], [y], s=size, color=SERIES[layer], edgecolor=SURFACE, linewidth=1.5, zorder=3)
        ax.text(x + 0.22, y, short(mod), va="center", ha="left", fontsize=6.6, color=INK, zorder=4)
    for layer in range(5):
        ax.text(layer * 3.2, height + 1.1, LAYER_NAMES[layer], ha="left", va="bottom",
                fontsize=9, fontweight="bold", color=INK)
        ax.scatter([layer * 3.2 - 0.25], [height + 1.3], s=40, color=SERIES[layer])
    ax.set_xlim(-1.6, 4 * 3.2 + 2.9)
    ax.set_ylim(0, height + 2.2)
    ax.axis("off")
    ax.text(0, -0.2, "Edges: imports between registered modules (always to the same or a higher layer). "
            "Marker area grows with the module's authored theorems.", fontsize=7, color=INK2)
    return _save(fig, out)


# ---------------------------------------------------------------- layer profile

def fig_layer_profile(summary: dict, evidence: dict, out: Path) -> Path:
    per = evidence["measured"]["lean"]["per_layer"]
    by = summary["declarations"]["by_layer"]
    panels = [("Modules", [per[str(l)]["modules"] for l in range(5)]),
              ("Authored theorems", [by[str(l)]["theorems"] for l in range(5)]),
              ("Lines of Lean", [per[str(l)]["lines"] for l in range(5)])]
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.2))
    for ax, (title, vals) in zip(axes, panels):
        bars = ax.bar(range(5), vals, color=SERIES[:5], width=0.66, edgecolor=SURFACE, linewidth=2)
        for b, v in zip(bars, vals):
            ax.text(b.get_x() + b.get_width() / 2, v, f"{v:,}", ha="center", va="bottom", fontsize=8, color=INK)
        ax.set_xticks(range(5), [f"L{l}" for l in range(5)])
        ax.set_title(title, loc="left")
        ax.set_ylim(0, max(vals) * 1.18)
        _grid(ax)
    return _save(fig, out)


# ---------------------------------------------------------------- axiom profile

PROFILE_ORDER = ["no axioms", "propext only", "propext + Quot.sound", "uses Classical.choice",
                 "registered premise", "tracked sorry"]


def fig_axiom_profile(summary: dict, out: Path) -> Path:
    by = summary["declarations"]["by_layer"]
    fig, ax = plt.subplots(figsize=(10, 3.4))
    for row, layer in enumerate(range(5)):
        prof = by[str(layer)]["axiom_profile"]
        total = sum(prof.values())
        left = 0.0
        narrow = []
        for k, name in enumerate(PROFILE_ORDER):
            n = prof.get(name, 0)
            if not n:
                continue
            w = n / total
            color = SERIES[k]
            ax.barh(4 - row, w, left=left, color=color, edgecolor=SURFACE, linewidth=2, height=0.62)
            if w > 0.06:
                ax.text(left + w / 2, 4 - row, str(n), ha="center", va="center", fontsize=8,
                        color=label_ink(color))
            else:  # too narrow for an inside label
                narrow.append(f"{name} {n}")
            left += w
        if narrow:
            ax.text(1.0, 4 - row + 0.43, " · ".join(narrow), ha="right", va="center", fontsize=7,
                    color=INK)
        ax.text(1.01, 4 - row, f"n = {total}", va="center", fontsize=8, color=INK2)
    ax.set_yticks(range(5), [LAYER_NAMES[l] for l in reversed(range(5))])
    ax.set_xlim(0, 1)
    ax.xaxis.set_major_formatter(matplotlib.ticker.PercentFormatter(1.0))
    _grid(ax, "x")
    handles = [Rectangle((0, 0), 1, 1, color=SERIES[k]) for k in range(len(PROFILE_ORDER))]
    ax.legend(handles, PROFILE_ORDER, ncol=3, frameon=False, fontsize=8, loc="upper center",
              bbox_to_anchor=(0.5, -0.16))
    ax.set_xlabel("Share of authored theorems by axiom profile (Lean.collectAxioms)")
    return _save(fig, out)


# ---------------------------------------------------------------- proof sizes

def fig_proof_sizes(decls: list[dict], summary: dict, out: Path) -> Path:
    fig, ax = plt.subplots(figsize=(10, 3.6))
    for layer in range(5):
        ys = sorted(d["value_size"] for d in decls if d["kind"] == "theorem" and d["layer"] == layer)
        n = len(ys)
        xs = [layer + ((i * 0.6180339887) % 1 - 0.5) * 0.5 for i in range(n)]
        ax.scatter(xs, ys, s=10, color=SERIES[layer], alpha=0.75, edgecolor="none", zorder=3)
        q = summary["declarations"]["by_layer"][str(layer)]["proof_size"]
        ax.add_patch(Rectangle((layer - 0.33, q["q1"]), 0.66, q["q3"] - q["q1"], fill=False,
                               edgecolor=INK, linewidth=1.0, zorder=4))
        ax.plot([layer - 0.33, layer + 0.33], [q["median"]] * 2, color=INK, linewidth=2, zorder=5)
        ax.text(layer, q["q3"] * 1.12, f"median {q['median']:g}", fontsize=7, color=INK, ha="center",
                va="bottom", bbox=dict(boxstyle="round,pad=0.15", facecolor=SURFACE, edgecolor="none"),
                zorder=6)
    ax.set_yscale("log")
    ax.set_xticks(range(5), LAYER_NAMES)
    ax.set_ylabel("Proof-term size\n(distinct sub-expressions)")
    _grid(ax)
    return _save(fig, out)


# ---------------------------------------------------------------- logic profile

LOGICS = [("CL", "CL"), ("K3", "K3"), ("LP", "LP"), ("FDE", "FDE"), ("FDEe", "FDEₑ")]


def fig_logic_profile(domain: dict, out: Path) -> Path:
    rows = domain["logic_profile"]
    fig, ax = plt.subplots(figsize=(7.2, 4.4))
    for i, r in enumerate(rows):
        for j, (key, _) in enumerate(LOGICS):
            ok = r[key]
            ax.add_patch(FancyBboxPatch((j + 0.06, len(rows) - 1 - i + 0.08), 0.88, 0.84,
                                        boxstyle="round,pad=0,rounding_size=0.06",
                                        color=SEQ[4] if ok else NEUTRAL, linewidth=0))
            ax.text(j + 0.5, len(rows) - 1 - i + 0.5, "valid" if ok else "fails", ha="center",
                    va="center", fontsize=8, color="#ffffff" if ok else INK2)
    ax.set_xlim(0, len(LOGICS))
    ax.set_ylim(0, len(rows))
    ax.set_xticks([j + 0.5 for j in range(len(LOGICS))], [lab for _, lab in LOGICS])
    ax.xaxis.tick_top()
    ax.set_yticks([len(rows) - 1 - i + 0.5 for i in range(len(rows))], [r["law"] for r in rows])
    ax.tick_params(length=0)
    for s in ax.spines.values():
        s.set_visible(False)
    totals = [sum(1 for r in rows if r[k]) for k, _ in LOGICS]
    for j, t in enumerate(totals):
        ax.text(j + 0.5, -0.35, f"{t}/{len(rows)}", ha="center", fontsize=8, color=INK2)
    return _save(fig, out)


# ---------------------------------------------------------------- argumentation census

def fig_af_census(summary: dict, out: Path) -> Path:
    census = summary["domain"]["af_census"]
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 3.4), sharey=True)
    for ax, key, title in [(axes[0], "stable_counts", "Stable semantics"), (axes[1], "cf2_counts", "CF2 semantics")]:
        sc = census[key]
        ks = [0, 1, 2, 3]
        for s, (name, color) in enumerate([("acyclic", SERIES[0]), ("cyclic", SERIES[1])]):
            vals = [sc.get(name, {}).get(str(k), 0) for k in ks]
            xs = [k + (s - 0.5) * 0.36 for k in ks]
            bars = ax.bar(xs, vals, width=0.34, color=color, edgecolor=SURFACE, linewidth=2,
                          label=f"{name} ({sum(vals)} relations)")
            for b, v in zip(bars, vals):
                if v:
                    ax.text(b.get_x() + b.get_width() / 2, v, str(v), ha="center", va="bottom", fontsize=8)
        ax.set_xticks(ks)
        ax.set_xlabel("Number of extensions")
        ax.set_title(title, loc="left")
        _grid(ax)
    axes[0].set_ylabel("Attack relations on 3 arguments")
    axes[0].legend(frameon=False, fontsize=8)
    return _save(fig, out)


# ---------------------------------------------------------------- OSHB stems

def fig_stems(domain: dict, out: Path) -> Path:
    rows = domain["oshb_coverage"]["stem_tokens"]
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 4.2), gridspec_kw={"width_ratios": [1.15, 1]})
    for ax, lang, color in [(axes[0], "hebrew", SERIES[0]), (axes[1], "aramaic", SERIES[1])]:
        sel = sorted((r for r in rows if r["lang"] == lang), key=lambda r: -r["tokens"])[:12][::-1]
        ys = range(len(sel))
        ax.barh(list(ys), [r["tokens"] for r in sel], color=color, height=0.7)
        ax.set_xscale("log")
        ax.set_yticks(list(ys), [r["stem"] for r in sel])
        for y, r in zip(ys, sel):
            ax.text(r["tokens"] * 1.08, y, f"{r['tokens']:,}", va="center", fontsize=7.5, color=INK2)
        total = sum(r["tokens"] for r in rows if r["lang"] == lang)
        n = sum(1 for r in rows if r["lang"] == lang)
        ax.set_title(f"{lang.capitalize()}: {n} stems attested, {total:,} verb tokens", loc="left")
        ax.set_xlabel("Verbal tokens (log scale)")
        ax.set_xlim(right=max(r["tokens"] for r in sel) * 4)
        _grid(ax, "x")
    return _save(fig, out)


# ---------------------------------------------------------------- corpus shards

def fig_shards(evidence: dict, out: Path) -> Path:
    shards = evidence["measured"]["shards"]["by_shard"]
    names = sorted(shards, key=lambda k: shards[k]["source_units"])
    fig, ax = plt.subplots(figsize=(7.4, 2.9))
    for y, name in enumerate(names):
        row = shards[name]
        ax.barh(y, row["units"], color=SERIES[0], height=0.62)
        if row["duplicate_texts"]:
            ax.barh(y, row["duplicate_texts"], left=row["units"], color=SERIES[3], height=0.62)
        note = f"{row['units']:,} addresses"
        if row["duplicate_texts"]:
            note += f" + {row['duplicate_texts']} repeated texts"
        ax.text(row["source_units"] * 1.06, y, note, va="center", fontsize=8, color=INK)
    ax.set_xscale("log")
    ax.set_yticks(range(len(names)), [n.replace("_", " ") for n in names])
    ax.set_xlim(right=max(shards[n]["source_units"] for n in names) * 9)
    ax.set_xlabel("Source units (log scale); repeated texts share one content address")
    _grid(ax, "x")
    return _save(fig, out)


# ---------------------------------------------------------------- apparatus

APP_EDITIONS = ["NA28", "NIV", "WH", "Treg", "RP"]


def fig_apparatus(app: dict, out: Path) -> Path:
    books = app["book_order"]
    fig, ax = plt.subplots(figsize=(7.2, 8.2))
    for i, book in enumerate(books):
        row = app["books"][book]
        for j, ed in enumerate(APP_EDITIONS):
            rate = row["agree"][ed] / row["units"] if row["units"] else 0.0
            color = SEQ[min(int(rate * len(SEQ)), len(SEQ) - 1)]
            ax.add_patch(Rectangle((j, i), 1, 1, facecolor=color, edgecolor=SURFACE, linewidth=1.5))
            ax.text(j + 0.5, i + 0.5, f"{100 * rate:.0f}", ha="center", va="center", fontsize=7,
                    color=label_ink(color) if color in ("#cce3fd", "#9dc8f7") else "#ffffff")
        ax.text(len(APP_EDITIONS) + 0.12, i + 0.5, f"{row['units']}", va="center", fontsize=7, color=INK2)
    ax.set_xlim(0, len(APP_EDITIONS) + 0.9)
    ax.set_ylim(len(books), 0)
    ax.set_xticks([j + 0.5 for j in range(len(APP_EDITIONS))] + [len(APP_EDITIONS) + 0.4],
                  APP_EDITIONS + ["units"])
    ax.xaxis.tick_top()
    ax.set_yticks([i + 0.5 for i in range(len(books))], books)
    ax.tick_params(length=0)
    for sp in ax.spines.values():
        sp.set_visible(False)
    total = app["agree_rate"]
    ax.set_xlabel("  ".join(f"{ed} {100 * total[ed]:.1f}%" for ed in APP_EDITIONS) + "  (all books)",
                  fontsize=8, color=INK2)
    return _save(fig, out)


# ---------------------------------------------------------------- Gate 4

def fig_gate4(log: list[dict], out: Path) -> Path:
    rows = sorted(log, key=lambda r: (r["verdict"] != "accepted", r["claimed_layer"], r["id"]))
    fig, ax = plt.subplots(figsize=(7.6, 0.36 * len(rows) + 0.9))
    for y, r in enumerate(rows):
        ok = r["verdict"] == "accepted"
        color = SERIES[2] if ok else SERIES[7]
        ax.add_patch(FancyBboxPatch((0.02, y + 0.15), 0.96, 0.7, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=color, edgecolor="none"))
        ax.text(0.5, y + 0.5, "accepted" if ok else "rejected", ha="center", va="center", fontsize=7.5,
                color="#ffffff")
        why = ", ".join(r["categories"]) if r["categories"] else (
            "registered premise" if r["registered_premises_used"] else "kernel-clean")
        ax.text(1.15, y + 0.5, f"{r['id']}  (L{r['claimed_layer']}, {r['tradition']})", va="center", fontsize=8)
        ax.text(5.1, y + 0.5, why, va="center", fontsize=8, color=INK2)
    ax.set_xlim(0, 7.6)
    ax.set_ylim(len(rows), 0)
    ax.axis("off")
    return _save(fig, out)


# ---------------------------------------------------------------- Menger on real isnād data

def fig_menger(menger: dict, out: Path) -> Path:
    certs = [c for c in menger["certificates"] if c["in_lean"]]
    counts: dict[tuple[int, int], int] = defaultdict(int)
    for c in certs:
        counts[(c["chains"], c["corroboration"])] += 1
    fig, ax = plt.subplots(figsize=(6.8, 4.0))
    top = max(c["chains"] for c in certs) + 1
    ax.plot([0, top], [0, top], color=GRID, linewidth=1.2, zorder=0)
    ax.text(4.6, 5.6, "diagonal: every counted\nchain independent", fontsize=7.5, color=INK2, ha="right")
    for (x, y), n in sorted(counts.items()):
        ax.scatter([x], [y], s=60 + 45 * n, color=SERIES[0], alpha=0.85, edgecolor=SURFACE, linewidth=1, zorder=2)
        if n > 1:
            ax.text(x, y, str(n), ha="center", va="center", fontsize=7, color="#ffffff", zorder=3)
    ax.set_xlim(0, top)
    ax.set_ylim(0, max(c["corroboration"] for c in certs) + 1.5)
    ax.set_xlabel("Chains counted in the bundle")
    ax.set_ylabel("Certified corroboration (exact)")
    ax.set_title(f"{len(certs)} kernel-checked certificates; numbers in markers count coincident bundles",
                 loc="left", fontsize=9)
    _grid(ax, "both")
    return _save(fig, out)


# ---------------------------------------------------------------- Benzmüller (2026) port

def fig_notes(notes: dict, out: Path) -> Path:
    rows = sorted(notes["per_module"].items(), key=lambda kv: (kv[1]["theorems"], kv[0]))
    fig, ax = plt.subplots(figsize=(7.4, 0.26 * len(rows) + 1.0))
    for y, (name, r) in enumerate(rows):
        ax.barh(y, r["theorems"], color=SERIES[0], height=0.7)
        note = f"{r['premises']} premises" if r["theorems"] else f"definitions only, {r['premises']} premises"
        ax.text(r["theorems"] + 0.4, y, note, va="center", fontsize=7, color=INK2)
    ax.set_yticks(range(len(rows)), [n for n, _ in rows], fontsize=7)
    ax.set_xlim(0, max(r["theorems"] for _, r in rows) * 1.35)
    ax.set_xlabel("Theorems ported (premises are hypotheses; no axioms)")
    _grid(ax, "x")
    return _save(fig, out)


# ---------------------------------------------------------------- Yijing

def _draw_hexagram(ax, x: float, y: float, lines: list[int], w: float = 0.62, h: float = 0.62) -> None:
    gap = h / 6
    for k, yang in enumerate(lines):  # k = 0 is the bottom line
        yy = y + 0.19 + k * gap
        if yang:
            ax.add_patch(Rectangle((x + 0.19, yy), w, gap * 0.55, color=INK, linewidth=0))
        else:
            seg = w * 0.42
            ax.add_patch(Rectangle((x + 0.19, yy), seg, gap * 0.55, color=INK, linewidth=0))
            ax.add_patch(Rectangle((x + 0.19 + w - seg, yy), seg, gap * 0.55, color=INK, linewidth=0))


def fig_yijing(domain: dict, out: Path) -> Path:
    order = list(range(7, -1, -1))  # Fu Xi: Qian … Kun
    names = ["Qian", "Dui", "Li", "Zhen", "Xun", "Kan", "Gen", "Kun"]
    colors = {63: SERIES[0], 0: SERIES[1], 42: SERIES[2], 21: SERIES[3]}
    fig, ax = plt.subplots(figsize=(7.4, 7.6))
    for h in domain["yijing"]:
        r, c = order.index(h["lower"]), order.index(h["upper"])
        x, y = c, 7 - r
        basin = h["nuclear2"]
        ax.add_patch(FancyBboxPatch((x + 0.05, y + 0.05), 0.9, 0.9, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=colors[basin] + "40", edgecolor=colors[basin], linewidth=1.2))
        _draw_hexagram(ax, x, y, h["lines"])
    ax.set_xlim(0, 8)
    ax.set_ylim(0, 8)
    ax.set_xticks([c + 0.5 for c in range(8)], names)
    ax.set_yticks([7 - r + 0.5 for r in range(8)], names)
    ax.set_xlabel("Upper trigram (Fu Xi order)")
    ax.set_ylabel("Lower trigram (Fu Xi order)")
    ax.tick_params(length=0)
    for s in ax.spines.values():
        s.set_visible(False)
    handles = [Rectangle((0, 0), 1, 1, facecolor=colors[k] + "40", edgecolor=colors[k]) for k in (63, 0, 42, 21)]
    labels = ["Qian (fixed point)", "Kun (fixed point)", "Jiji (2-cycle)", "Weiji (2-cycle)"]
    ax.legend(handles, labels, ncol=4, frameon=False, fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.07))
    ax.set_title("Second nuclear iterate of every hexagram", loc="left")
    return _save(fig, out)


# ---------------------------------------------------------------- sandhi

SUTRA_ORDER = ["6.1.101", "6.1.88", "6.1.87", "6.1.77", "6.1.78"]
SUTRA_NAMES = {"6.1.101": "6.1.101 dīrgha", "6.1.88": "6.1.88 vṛddhi", "6.1.87": "6.1.87 guṇa",
               "6.1.77": "6.1.77 yaṇ", "6.1.78": "6.1.78 ayādi"}


def fig_sandhi(domain: dict, out: Path) -> Path:
    rows = domain["sandhi"]
    vowels = []
    for r in rows:
        if r["left"] not in vowels:
            vowels.append(r["left"])
    fig, ax = plt.subplots(figsize=(8.6, 8.2))
    for r in rows:
        i, j = vowels.index(r["left"]), vowels.index(r["right"])
        color = SERIES[SUTRA_ORDER.index(r["sutra"])]
        ax.add_patch(Rectangle((j, len(vowels) - 1 - i), 1, 1, facecolor=color, edgecolor=SURFACE, linewidth=2))
        ax.text(j + 0.5, len(vowels) - 1 - i + 0.5, r["output"], ha="center", va="center",
                fontsize=7.5, color=label_ink(color))
    ax.set_xlim(0, len(vowels))
    ax.set_ylim(0, len(vowels))
    ax.set_xticks([j + 0.5 for j in range(len(vowels))], vowels)
    ax.set_yticks([len(vowels) - 1 - i + 0.5 for i in range(len(vowels))], vowels)
    ax.xaxis.tick_top()
    ax.set_xlabel("Initial vowel of the second word")
    ax.xaxis.set_label_position("top")
    ax.set_ylabel("Final vowel of the first word")
    ax.tick_params(length=0)
    for s in ax.spines.values():
        s.set_visible(False)
    handles = [Rectangle((0, 0), 1, 1, color=SERIES[k]) for k in range(len(SUTRA_ORDER))]
    ax.legend(handles, [SUTRA_NAMES[s] for s in SUTRA_ORDER], ncol=5, frameon=False, fontsize=8,
              loc="upper center", bbox_to_anchor=(0.5, -0.02))
    return _save(fig, out)


# ---------------------------------------------------------------- psalms

def fig_psalms(domain: dict, out: Path) -> Path:
    rows = domain["psalms"]
    bands = {0: ("same number", 2, SERIES[0]), -1: ("LXX = MT − 1", 1, SERIES[1]),
             None: ("refused (merge or split)", 0, SERIES[7])}
    fig, ax = plt.subplots(figsize=(10, 2.6))
    for r in rows:
        key = None if r["lxx"] is None else r["lxx"] - r["mt"]
        _, y, color = bands[key]
        ax.add_patch(Rectangle((r["mt"] - 0.5, y - 0.32), 1, 0.64, facecolor=color,
                               edgecolor=SURFACE, linewidth=0.6))
    refused = [r["mt"] for r in rows if r["lxx"] is None]
    runs: list[list[int]] = []
    for n in refused:
        if runs and n == runs[-1][-1] + 1:
            runs[-1].append(n)
        else:
            runs.append([n])
    for run in runs:
        text = str(run[0]) if len(run) == 1 else f"{run[0]}–{run[-1]}"
        ax.text((run[0] + run[-1]) / 2, -0.55, text, ha="center", va="top", fontsize=7.5, color=INK)
    ax.set_yticks([v[1] for v in bands.values()], [v[0] for v in bands.values()])
    ax.set_xlim(0.5, 150.5)
    ax.set_ylim(-1.1, 2.5)
    ax.set_xticks([1, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150])
    ax.set_xlabel("Masoretic psalm number")
    ax.tick_params(axis="y", length=0)
    ax.spines["left"].set_visible(False)
    return _save(fig, out)


# ---------------------------------------------------------------- syadvada

BHANGA_ORDER = ["asti", "nasti", "avaktavya", "asti-nasti", "asti-avaktavya", "nasti-avaktavya"]


def fig_syadvada(domain: dict, out: Path) -> Path:
    outcomes: dict[tuple[str, str], set[str]] = defaultdict(set)
    for r in domain["syadvada"]:
        outcomes[(r["p"], r["q"])].add(r["conj"])
    present = [b for b in BHANGA_ORDER if any(b in k for k in outcomes)]
    fig, ax = plt.subplots(figsize=(8, 6.4))
    for i, bp in enumerate(present):
        for j, bq in enumerate(present):
            res = sorted(outcomes.get((bp, bq), set()))
            if not res:
                continue
            multi = len(res) > 1
            ax.add_patch(Rectangle((j, len(present) - 1 - i), 1, 1, facecolor=SEQ[4] if multi else SEQ[0],
                                   edgecolor=SURFACE, linewidth=2))
            ax.text(j + 0.5, len(present) - 1 - i + 0.5, "\n".join(res), ha="center", va="center",
                    fontsize=6.4, color="#ffffff" if multi else INK)
    ax.set_xlim(0, len(present))
    ax.set_ylim(0, len(present))
    ax.set_xticks([j + 0.5 for j in range(len(present))], present, rotation=30, ha="left")
    ax.set_yticks([len(present) - 1 - i + 0.5 for i in range(len(present))], present)
    ax.xaxis.tick_top()
    ax.tick_params(length=0)
    for s in ax.spines.values():
        s.set_visible(False)
    handles = [Rectangle((0, 0), 1, 1, color=SEQ[0]), Rectangle((0, 0), 1, 1, color=SEQ[4])]
    ax.legend(handles, ["conjunction determined", "not determined (two outcomes)"], ncol=2, frameon=False,
              fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.02))
    ax.set_ylabel("bhaṅga of p")
    ax.set_xlabel("bhaṅga of q")
    ax.xaxis.set_label_position("top")
    return _save(fig, out)


# ---------------------------------------------------------------- registry

FIGURES = [
    ("fig:architecture", "architecture.png", "Module dependency graph of the five layers",
     "Registered modules in five columns L0 to L4; lines are imports, which only point to the same or a higher layer; marker area grows with authored theorems."),
    ("fig:layer-profile", "layer_profile.png", "Modules, authored theorems and lines of Lean per layer",
     "Three bar charts, one per measure, comparing layers L0 to L4."),
    ("fig:axiom-profile", "axiom_profile.png", "Axiom profile of authored theorems per layer",
     "Stacked horizontal bars per layer showing the share of theorems using no axioms, propext only, propext with Quot.sound, Classical.choice, a registered premise, or the tracked sorry."),
    ("fig:proof-sizes", "proof_sizes.png", "Proof-term sizes per layer",
     "Strip plot on a logarithmic scale of the number of distinct sub-expressions in each theorem's proof term, with median and interquartile box per layer."),
    ("fig:logic-profile", "logic_profile.png", "Validity of ten inference forms in five logics",
     "Grid of ten inference forms by five logics (classical, K3, LP, FDE, FDE with Priest's fifth value); each cell says whether the form is valid."),
    ("fig:af-census", "af_census.png", "Stable and CF2 extensions of all attack relations on three arguments",
     "Two panels of grouped bars: the number of attack relations with zero to three stable extensions, and with one to three CF2 extensions, each split into acyclic and cyclic relations."),
    ("fig:stems", "stems.png", "Verbal stems over the Westminster Leningrad Codex",
     "Two horizontal bar charts on a logarithmic scale of verb tokens per stem, Hebrew and Aramaic, computed by the verified OSHB parser over every morphology code of the committed shard."),
    ("fig:shards", "shards.png", "Pinned-upstream corpus shards",
     "Horizontal bars on a logarithmic scale of source units per shard, split into distinct content addresses and repeated texts that share an address."),
    ("fig:apparatus", "apparatus.png", "Agreement of five editions with the SBLGNT across its apparatus",
     "Heat map of the 27 New Testament books against NA28, NIV, Westcott-Hort, Tregelles and Robinson-Pierpont; each cell gives the percentage of the book's apparatus units where that edition prints the SBLGNT reading."),
    ("fig:gate4", "gate4.png", "Gate 4 proposal-verification log",
     "One row per candidate formalization with its verdict, claimed layer, tradition and the reason for rejection, or kernel-clean for accepted candidates."),
    ("fig:gate4-llm", "gate4_llm.png", "Gate 4 on blind language-model proposals",
     "One row per single-shot model proposal with the gate's verdict, the claimed layer, the tradition and the reason for rejection, or kernel-clean for accepted proposals."),
    ("fig:menger", "menger.png", "Exact corroboration on a real isnād dataset",
     "Scatter of chains counted against the certified corroboration number for each kernel-checked certificate, with the diagonal where every chain would be independent; marker size and the number inside count coincident bundles."),
    ("fig:notes", "notes.png", "The Benzmüller (2026) dataset with explicit premises",
     "Horizontal bars of the number of theorems ported per module, each labelled with the number of premise classes that replace the module's axioms."),
    ("fig:yijing", "yijing.png", "Nuclear-hexagram dynamics",
     "Eight by eight grid of hexagrams by lower and upper trigram, each tinted by the attractor reached after two nuclear steps."),
    ("fig:sandhi", "sandhi.png", "The 144 vowel junctions of Pāṇinian sandhi",
     "Twelve by twelve grid of first-word final vowel against second-word initial vowel, coloured by the sūtra that fires and labelled with the output."),
    ("fig:psalms", "psalms.png", "Masoretic to Septuagint psalm numbering",
     "Strip over psalms 1 to 150 showing where the Greek number equals the Hebrew, is one less, or where the certified alignment refuses a merge or split."),
    ("fig:syadvada", "syadvada.png", "Non-compositionality of sevenfold predication",
     "Grid of the bhaṅga of p against the bhaṅga of q listing the possible bhaṅgas of their conjunction; darker cells admit two outcomes."),
]


def build_all(root: Path, out_dir: Path) -> list[Path]:
    """Render every figure and write ``figure_registry.json``."""
    from stats import load_declarations, load_domain

    stats_dir = root / "data" / "stats"
    summary = json.loads((stats_dir / "summary.json").read_text(encoding="utf-8"))
    decls = load_declarations(stats_dir / "declarations.jsonl")
    domain = load_domain(stats_dir / "domain.jsonl")
    evidence = json.loads((root / "data" / "evidence.json").read_text(encoding="utf-8"))
    summary["_decls"] = decls
    paths = [
        fig_architecture(root / "lean", summary, out_dir / "architecture.png"),
        fig_layer_profile(summary, evidence, out_dir / "layer_profile.png"),
        fig_axiom_profile(summary, out_dir / "axiom_profile.png"),
        fig_proof_sizes(decls, summary, out_dir / "proof_sizes.png"),
        fig_logic_profile(domain, out_dir / "logic_profile.png"),
        fig_af_census(summary, out_dir / "af_census.png"),
        fig_stems(domain, out_dir / "stems.png"),
        fig_shards(evidence, out_dir / "shards.png"),
        fig_apparatus(json.loads((root / "data/stats/apparatus.json").read_text(encoding="utf-8")),
                      out_dir / "apparatus.png"),
        fig_gate4([json.loads(line) for line in (root / "data/gate4/log.jsonl").read_text(encoding="utf-8").splitlines()
                   if line.strip()], out_dir / "gate4.png"),
        fig_gate4([json.loads(line) for line in (root / "data/gate4/llm/log.jsonl").read_text(encoding="utf-8").splitlines()
                   if line.strip()], out_dir / "gate4_llm.png"),
        fig_menger(json.loads((root / "data/stats/menger.json").read_text(encoding="utf-8")), out_dir / "menger.png"),
        fig_notes(json.loads((root / "data/stats/notes_port.json").read_text(encoding="utf-8")), out_dir / "notes.png"),
        fig_yijing(domain, out_dir / "yijing.png"),
        fig_sandhi(domain, out_dir / "sandhi.png"),
        fig_psalms(domain, out_dir / "psalms.png"),
        fig_syadvada(domain, out_dir / "syadvada.png"),
    ]
    registry = {
        label: {"figure_id": f"figure_{i:03d}", "filename": fname, "caption": caption, "label": label,
                "section": "Statistics and visualizations", "width": "0.95\\textwidth", "placement": "h",
                "generated_by": "scripts/figures.py",
                "metadata": {"alt_text": alt, "source": "Lean reports (Reports/Stats.lean, Reports/Export.lean)"}}
        for i, (label, fname, caption, alt) in enumerate(FIGURES)
    }
    (out_dir / "figure_registry.json").write_text(json.dumps(registry, indent=2, ensure_ascii=False) + "\n",
                                                  encoding="utf-8")
    return paths

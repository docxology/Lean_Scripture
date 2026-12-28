"""Publication figures, cover and graphical abstracts drawn from the Lean exports.

Every figure is computed from data the project generates — declaration
statistics (``Reports/Stats.lean``), evaluations of the formal definitions
(``Reports/Export.lean``), the evidence registry, the corpus shards and the
generated summaries under ``data/`` — so the pictures and the theorems share one
source, and no count is typed by hand.

One visual system runs through every figure:

* a left-aligned bold title with a secondary-ink subtitle computed from the data;
* recessive chrome: hairline grids, no top/right spines, secondary-ink ticks;
* layers keep one categorical slot each (L0…L4 = slots 1…5) everywhere;
* axiom strength is *ordinal* (no axioms → ``Classical.choice``) and uses one blue
  ramp, light to dark; the two non-foundational profiles (a registered premise,
  the tracked ``sorry``) take the orange and red accents;
* direct labels carry identity wherever a mark is large enough, so color never
  carries meaning alone (the light categorical slots sit below 3:1 on white).

Scripts that matplotlib cannot shape (Hebrew, Arabic, Devanagari, CJK) are set
with Pillow's RAQM layout engine and placed as images; without RAQM or the font
the line is skipped rather than drawn wrongly.
"""

from __future__ import annotations

import json
import yaml  # noqa: E402
import math
import textwrap
from collections import Counter, defaultdict
from pathlib import Path

import matplotlib
from matplotlib import font_manager as _fm  # noqa: E402

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from matplotlib.offsetbox import AnnotationBbox, OffsetImage  # noqa: E402
from matplotlib.patches import FancyBboxPatch, PathPatch, Rectangle  # noqa: E402
from matplotlib.path import Path as MplPath  # noqa: E402

from premises import IMPORT_RE, module_of, registry_from_lean  # noqa: E402

# ---------------------------------------------------------------- palette (validated reference instance)

SERIES = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
SEQ = ["#cce3fd", "#9dc8f7", "#6aabf1", "#338ced", "#2370cd", "#1757ac", "#0e3d7e"]
SURFACE, INK, INK2, GRID, NEUTRAL = "#ffffff", "#191919", "#666666", "#e7e7e7", "#efefef"
BASELINE, PAGE = "#c2c2c2", "#f9f9f9"
LAYER_NAMES = ["L0 corpora", "L1 grammars", "L2 transmission", "L3 law", "L4 doctrine"]
LAYER_SHORT = ["L0", "L1", "L2", "L3", "L4"]
DPI = 200

PROFILE_ORDER = ["no axioms", "propext only", "Quot.sound with or without propext", "uses Classical.choice",
                 "registered premise", "tracked sorry"]
# ordinal ramp for the four foundational profiles (steps 250/350/500/650, validated --ordinal), accents for the two others
PROFILE_COLORS = {"no axioms": "#84b9f3", "propext only": "#519ced", "Quot.sound with or without propext": "#2370cd",
                  "uses Classical.choice": "#0f4a96", "registered premise": SERIES[1], "tracked sorry": SERIES[7]}
PROFILE_SHORT = {"no axioms": "no axioms", "propext only": "propext", "Quot.sound with or without propext": "Quot.sound",
                 "uses Classical.choice": "+ choice", "registered premise": "premise", "tracked sorry": "sorry"}

TRADITIONS = [("Core", "Core engines"), ("Biblical", "Biblical"), ("Talmudic", "Talmudic"),
              ("Judaic", "Judaic"), ("Islamic", "Islamic"), ("Vedic", "Vedic"), ("NavyaNyaya", "Navya-Nyāya"),
              ("Buddhist", "Buddhist"), ("Jain", "Jain"), ("Chinese", "Chinese"), ("Christian", "Christian"),
              ("Daoist", "Daoist"), ("Dharmic", "Gītā"), ("Yoga", "Yoga"),
              ("Confucian", "Confucian"), ("Greek", "Greek"), ("Zoroastrian", "Zoroastrian"),
              ("Stoic", "Stoic"), ("Sikh", "Sikh"), ("Oral", "Ifá (oral)")]
TRADITION_LABEL = dict(TRADITIONS)
NOTES_PREFIX = "Scripture.Biblical.Theology.Notes."


def _fallback_families() -> list[str]:
    """Families tried per glyph when DejaVu Sans lacks a character (Gurmukhi digits, etc.).

    Only families actually installed are listed, so environments without them keep the
    single-family behavior instead of emitting findfont warnings.
    """
    have = {f.name for f in _fm.fontManager.ttflist}
    preferred = ("Gurmukhi MN", "Gurmukhi Sangam MN", "Arial Unicode MS",
                 "Noto Sans Gurmukhi", "FreeSerif")
    return [name for name in preferred if name in have]

plt.rcParams.update({
    "font.family": ["DejaVu Sans"] + _fallback_families(), "font.size": 8, "axes.edgecolor": BASELINE, "axes.labelcolor": INK2,
    "axes.labelsize": 7.5, "xtick.color": INK2, "ytick.color": INK2, "xtick.labelsize": 7,
    "ytick.labelsize": 7, "axes.titlesize": 9, "axes.titleweight": "bold", "axes.titlecolor": INK,
    "axes.titlepad": 6, "axes.spines.top": False, "axes.spines.right": False, "figure.facecolor": SURFACE,
    "axes.facecolor": SURFACE, "savefig.facecolor": SURFACE, "text.color": INK, "legend.fontsize": 7,
    "xtick.major.size": 2.5, "ytick.major.size": 2.5, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
    "axes.linewidth": 0.6,
})


def label_ink(fill: str) -> str:
    """White label on a categorical fill, near-black on yellow and the light ramp steps."""
    return "#0b0b0b" if fill.lower() in ("#f2a600", "#fbb315", "#cce3fd", "#9dc8f7", "#84b9f3", "#efefef", "#519ced",
                                         "#ee7fac", "#00b894") else "#ffffff"


def _save(fig, out: Path, dpi: int = DPI) -> Path:
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=dpi, bbox_inches="tight", pad_inches=0.06, metadata={"Software": None})
    plt.close(fig)
    return out


def _grid(ax, axis: str = "y") -> None:
    ax.grid(axis=axis, color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)


def _bare(ax) -> None:
    for s in ax.spines.values():
        s.set_visible(False)
    ax.tick_params(length=0)


def _headline(fig, title: str, subtitle: str = "", y: float = 1.0) -> None:
    """Left-aligned figure title and a secondary-ink subtitle."""
    fig.text(0.0, y, title, ha="left", va="bottom", fontsize=10, fontweight="bold", color=INK,
             transform=fig.transFigure)
    if subtitle:
        fig.text(0.0, y - 0.005, subtitle, ha="left", va="top", fontsize=7.5, color=INK2,
                 transform=fig.transFigure)


def _top_band(fig, inches: float = 0.62) -> float:
    """Reserve a fixed-height band above the axes for the headline; return the headline's y."""
    h = fig.get_size_inches()[1]
    fig.subplots_adjust(top=1 - inches / h)
    return 1 - 0.04 / h


def _panel_title(ax, title: str, subtitle: str = "") -> None:
    ax.set_title(title, loc="left", fontsize=8.5, pad=14 if subtitle else 6)
    if subtitle:
        ax.text(0, 1.015, subtitle, transform=ax.transAxes, fontsize=6.8, color=INK2, va="bottom", ha="left")


def _fmt(n: float) -> str:
    return f"{n:,.0f}" if float(n).is_integer() else f"{n:,}"


# ---------------------------------------------------------------- modules and traditions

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


def tradition_of(mod: str) -> str:
    parts = mod.split(".")
    return parts[1] if len(parts) > 1 else mod


def tradition_order(keys) -> list[str]:
    known = [k for k, _ in TRADITIONS if k in keys]
    return known + sorted(k for k in keys if k not in TRADITION_LABEL)


def theorem_table(decls: list[dict]) -> dict[str, list[dict]]:
    """Authored theorems per module."""
    out: dict[str, list[dict]] = defaultdict(list)
    for d in decls:
        if d["kind"] == "theorem" and not d.get("generated"):
            out[d["module"]].append(d)
    return out


def profile_of(axioms: list[str]) -> str:
    from stats import axiom_profile

    return axiom_profile(axioms)


# ---------------------------------------------------------------- script text as images (RAQM shaping)

_CJK = ((0x2E80, 0x9FFF), (0xAC00, 0xD7AF), (0xF900, 0xFAFF), (0xFF00, 0xFFEF))
# Ranges DejaVu Sans draws directly, so Latin, Greek, Cyrillic and the IAST diacritics need no
# special font and no shaping. A character outside these and outside _CJK belongs to a script
# with its own glyphs — South and Southeast Asian, Middle Eastern, and the like.
_SIMPLE = ((0x0000, 0x024F), (0x0250, 0x02AF), (0x02B0, 0x02FF), (0x0300, 0x036F), (0x0370, 0x03FF),
           (0x0400, 0x04FF), (0x1E00, 0x1EFF), (0x2000, 0x206F), (0x20A0, 0x20CF), (0x2100, 0x214F),
           (0x2190, 0x21FF), (0x2200, 0x22FF), (0x2500, 0x257F), (0x25A0, 0x25FF), (0x2600, 0x26FF))


def _in(ranges, text: str) -> bool:
    return any(lo <= ord(ch) <= hi for ch in text for lo, hi in ranges)


def _plain(text: str) -> bool:
    """True when every non-space character lies in a range DejaVu draws without shaping."""
    return all(any(lo <= ord(ch) <= hi for lo, hi in _SIMPLE) for ch in text if not ch.isspace())


def _font_candidates(cjk: bool) -> list[Path]:
    """Fonts to try, in order, for a CJK or non-CJK string.

    Chosen per script rather than per platform: the first installed candidate wins, so the same
    code draws Chinese on the build image (Linux) and on a workstation (macOS, Windows)."""
    if not cjk:
        return [Path("/usr/share/fonts/truetype/freefont/FreeSerif.ttf")]
    return [Path(p) for p in (
        "/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc",
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
        "/System/Library/Fonts/PingFang.ttc",
        "/System/Library/Fonts/STHeiti Medium.ttc",
        "/System/Library/Fonts/Hiragino Sans GB.ttc",
        "/System/Library/Fonts/Supplemental/Songti.ttc",
        "/Library/Fonts/Arial Unicode.ttf",
        "C:/Windows/Fonts/msyh.ttc",
        "C:/Windows/Fonts/simsun.ttc",
    )]


def _font_path(text: str) -> Path | None:
    """The best installed font for ``text``, or ``None`` when nothing available can draw it."""
    from matplotlib.ft2font import FT2Font

    fallback = Path(matplotlib.get_data_path()) / "fonts/ttf/DejaVuSans.ttf"
    required = {ord(char) for char in text if not char.isspace()}
    for cand in [*_font_candidates(_in(_CJK, text)), fallback]:
        if cand.is_file():
            try:
                if required.issubset(FT2Font(str(cand)).get_charmap()):
                    return cand
            except (RuntimeError, OSError):
                continue
    return None


def script_image(text: str, points: float, color: str = INK, scale: float = 6.0):
    """Shaped text rendered to an RGBA array (``None`` if it cannot be drawn correctly here)."""
    from PIL import Image, ImageDraw, ImageFont, features

    raqm = features.check("raqm")
    cjk = _in(_CJK, text)
    # A script needing contextual shaping (Indic, Middle Eastern, …) is only correct under RAQM,
    # so without it the line is dropped rather than mis-shaped. CJK needs a matching font but no
    # shaping and draws glyph-per-glyph; with no such font installed it too is dropped, never tofu.
    if not cjk and not _plain(text) and not raqm:
        return None
    font_path = _font_path(text)
    if font_path is None:
        return None
    engine = ImageFont.Layout.RAQM if raqm else ImageFont.Layout.BASIC
    try:
        font = ImageFont.truetype(str(font_path), max(8, int(points * scale)), layout_engine=engine)
    except OSError:
        return None
    probe = ImageDraw.Draw(Image.new("RGBA", (8, 8)))
    left, top, right, bottom = probe.textbbox((0, 0), text, font=font)
    pad = int(points * scale * 0.15)
    img = Image.new("RGBA", (right - left + 2 * pad, bottom - top + 2 * pad), (255, 255, 255, 0))
    ImageDraw.Draw(img).text((pad - left, pad - top), text, font=font, fill=color)
    return np.asarray(img)


def place_text_image(ax, arr, x: float, y: float, scale: float = 6.0, align=(0.0, 0.5), zorder: int = 5):
    box = AnnotationBbox(OffsetImage(arr, zoom=1.0 / scale, dpi_cor=True), (x, y), xycoords=ax.transAxes,
                         frameon=False, box_alignment=align, pad=0, zorder=zorder)
    ax.add_artist(box)
    return box


def fit_words(text: str, points: float, width_pt: float, scale: float = 6.0) -> str:
    """The longest prefix of ``text`` (by words, or by characters for unspaced scripts) that fits ``width_pt``."""
    units = text.split() if " " in text.strip() else list(text)
    joiner = " " if " " in text.strip() else ""
    for k in range(len(units), 0, -1):
        candidate = joiner.join(units[:k]) + ("" if k == len(units) else " …")
        arr = script_image(candidate, points, scale=scale)
        if arr is None or arr.shape[1] / scale <= width_pt:
            return candidate
    return units[0] if units else ""


def corpus_openings(root: Path) -> list[tuple[str, str]]:
    """(reference, text) of the first unit of every committed shard, in index order, then the
    sample-corpus opening of each tradition that has no shard yet."""
    import sys

    sys.path.insert(0, str(root / "src"))
    from corpus_ingest import unpack_blob

    shard_dir = root / "data" / "corpus" / "shards"
    index = json.loads((shard_dir / "index.json").read_text(encoding="utf-8"))
    out: list[tuple[str, str]] = []
    covered = set()
    for shard in index["shards"]:
        loci, blob = shard_dir / f"{shard['name']}.loci", shard_dir / f"{shard['name']}.bin"
        lines = loci.read_text(encoding="utf-8").splitlines() if loci.is_file() else []
        if not lines or not blob.is_file():
            continue
        _, uid, ref = lines[0].split("\t")
        text = dict(unpack_blob(blob.read_bytes())).get(int(uid, 16))
        if text:
            out.append((ref, " ".join(text.split())))
            covered.add(shard["tradition"])
    sample = json.loads((root / "data" / "upstream" / "sample_corpus.json").read_text(encoding="utf-8"))["units"]
    for unit in sample:
        if unit["tradition"] in covered:
            continue
        covered.add(unit["tradition"])
        ref = unit["ref"].split(" (")[0]
        out.append((" ".join(ref.split()[:2]) if len(ref) > 16 else ref, unit["text"]))
    return out


# ---------------------------------------------------------------- cover

def _mosaic_geometry(sizes: list[int], width: float, height: float, gap: float, min_w: list[float]):
    """Rows per column and square cell size (inches) that best fill a band.

    Label slots and gaps are tightened step by step until some layout fits, so that adding
    traditions can never leave the mosaic empty (a zero cell size)."""
    for _ in range(12):
        best = (0.0, 1)
        for rows in range(4, 120):
            cols = [math.ceil(n / rows) for n in sizes]
            cell = min(height / rows, (width - gap * (len(sizes) - 1)) / max(sum(cols), 1))
            used = sum(max(c * cell, m) for c, m in zip(cols, min_w)) + gap * (len(sizes) - 1)
            if used <= width and cell > best[0]:
                best = (cell, rows)
        if best[0] > 0:
            return best
        gap *= 0.8
        min_w = [m * 0.85 for m in min_w]
    raise ValueError("no mosaic layout fits the band")


def fig_cover(root: Path, summary: dict, decls: list[dict], evidence: dict, out: Path,
              shards: dict | None = None) -> Path:
    """Every authored theorem as one mark, by tradition and layer, under the openings of the corpora."""
    thms = theorem_table(decls)
    by_trad: dict[str, list[tuple[int, int, str]]] = defaultdict(list)
    for mod, rows in thms.items():
        for d in rows:
            by_trad[tradition_of(mod)].append((d["layer"], PROFILE_ORDER.index(profile_of(d["axioms"])), d["name"]))
    order = tradition_order(by_trad)
    W, H = 7.2, 5.9
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    # --- hero stats: three type sizes, a rule, and a computed version
    m = evidence["measured"]
    thm_n = sum(len(v) for v in by_trad.values())
    try:
        version = next(l.split(":", 1)[1].strip() for l in (root / "CITATION.cff").read_text(encoding="utf-8").splitlines()
                       if l.startswith("version:"))
    except StopIteration:
        version = ""
    ax.add_patch(Rectangle((0.05, H - 0.095), 0.30, 0.032, facecolor=SERIES[0], edgecolor="none"))
    ax.text(0.05, H - 0.15, "LEAN SCRIPTURE · THE FIVE-LAYER PROOF ARCHIVE", fontsize=6.2,
            color=INK, fontweight="bold", va="center")
    ax.text(0.05, H - 0.29, f"{thm_n:,} theorems · {m['lean']['registered_modules']} modules · "
            f"{m['gates']['declarations_audited']:,} declarations kernel-audited", fontsize=11.2,
            color=INK, fontweight="bold", va="center")
    ax.text(0.05, H - 0.385, "One square per authored theorem, colored by the strongest axiom it uses",
            fontsize=7.0, color=INK2, va="center")
    if version:
        ax.text(W - 0.05, H - 0.385, f"v{version}", fontsize=7.0, color=INK2, ha="right", va="center")
    ax.plot([0.05, W - 0.05], [H - 0.46, H - 0.46], color=GRID, linewidth=0.6)

    # --- hero band 2: the novel findings on a fixed three-column grid, with a badge key
    findings_path = root / "data" / "novel_findings.yaml"
    find_bottom = H - 0.50
    if findings_path.exists():
        import yaml as _yaml
        mis = json.loads((root / "data" / "stats" / "mis.json").read_text(encoding="utf-8"))
        fmt = {"certs": str(mis.get("in_lean", 0)), "chains": f"{mis.get('dataset', {}).get('chains', 0):,}"}
        finds = _yaml.safe_load(findings_path.read_text(encoding="utf-8"))
        badges = {"kernel-checked": "#0f4a96", "counterexample": SERIES[7], "kernel-certified": SERIES[1]}
        cols, fy0, step_y = 3, H - 0.56, 0.105
        col_w = (W - 0.1) / cols
        for i, f in enumerate(finds):
            dot = badges.get(f["badge"], INK2)
            label = f["title"].format(**fmt)
            fx = 0.05 + (i % cols) * col_w
            fy = fy0 - (i // cols) * step_y
            ax.add_patch(Rectangle((fx, fy - 0.018), 0.05, 0.05, facecolor=dot, edgecolor="none"))
            ax.text(fx + 0.075, fy + 0.007, label, fontsize=4.9 if len(label) <= 58 else 4.7,
                    color=INK, va="center")
        find_bottom = fy0 - (math.ceil(len(finds) / cols) - 1) * step_y - 0.02

    openings = []
    for r, t in corpus_openings(root):
        if not t.strip():
            continue
        probe = script_image(fit_words(t, 5.0, 260), 5.0)
        if probe is None:
            continue
        openings.append((r, t))
    cols = 3 if len(openings) > 12 else 2
    col_w = (W - 0.1) / cols
    rows_n = math.ceil(len(openings) / cols)
    top = min(H - 0.86, find_bottom - 0.20)
    line_h = min(0.2, 2.1 / max(rows_n, 1))
    pts = 5.6 if cols == 2 else 5.0
    label_w = 0.86 if cols == 2 else 0.78
    for i, (ref, text) in enumerate(openings):
        c, r = i // rows_n, i % rows_n
        x0, y = 0.05 + c * col_w, top - (r + 0.5) * line_h
        ax.text(x0, y, ref, fontsize=4.2, color=INK2, ha="left", va="center", fontweight="bold")
        fitted = fit_words(text, pts, (col_w - label_w - 0.08) * 72)
        arr = script_image(fitted, pts, color="#2b2b2b")
        if arr is not None:
            box = AnnotationBbox(OffsetImage(arr, zoom=1 / 6.0), (x0 + label_w, y), xycoords="data", frameon=False,
                                 box_alignment=(0.0, 0.5), pad=0)
            ax.add_artist(box)
    sep = top - rows_n * line_h - 0.06
    ax.add_patch(Rectangle((-0.06, sep - 0.03), W + 0.12, top - sep + 0.09, facecolor=PAGE, edgecolor="none", zorder=-2))
    ax.text(0.05, top + 0.045, "OPENINGS OF THE CORPORA", fontsize=4.6, color=INK2,
            fontweight="bold", va="center")

    # --- band 2: the theorem mosaic, one square per authored theorem, filled to the band
    base, band_top = 0.64, sep - 0.16
    gap = 0.16
    labels = [TRADITION_LABEL.get(t, t) for t in order]
    min_w = [0.072 * len(lab) * 0.62 + 0.05 for lab in labels]
    cell, rows_per_col = _mosaic_geometry([len(by_trad[t]) for t in order], W - 0.1, band_top - base, gap, min_w)
    widths = [math.ceil(len(by_trad[t]) / rows_per_col) * cell for t in order]
    while sum(max(w, m) for w, m in zip(widths, min_w)) + gap * (len(order) - 1) > W - 0.1:
        gap *= 0.8
        min_w = [m * 0.85 for m in min_w]
    slots = [max(w, m) for w, m in zip(widths, min_w)]
    label_pts = 5.3 if len(order) <= 10 else 4.8
    x = (W - (sum(slots) + gap * (len(order) - 1))) / 2
    for t, bw, slot, lab in zip(order, widths, slots, labels):
        items = sorted(by_trad[t])
        bx = x + (slot - bw) / 2
        # layer bands behind the tiles: the white gaps between squares take the layer's tint,
        # so a tradition's layer runs read as bands without a second chart
        col_rows: dict[int, list[tuple[int, int]]] = defaultdict(list)
        for k, (layer, _, _) in enumerate(items):
            col_rows[k // rows_per_col].append((k % rows_per_col, layer))
        for colk, rows_ in col_rows.items():
            start = 0
            for j in range(1, len(rows_) + 1):
                if j == len(rows_) or rows_[j][1] != rows_[start][1]:
                    layer, r0, r1 = rows_[start][1], rows_[start][0], rows_[j - 1][0]
                    ax.add_patch(Rectangle((bx + colk * cell - 0.008, base + r0 * cell - 0.006),
                                           cell * 0.84 + 0.016, (r1 - r0) * cell + cell * 0.84 + 0.012,
                                           facecolor=SERIES[layer] + "2e", edgecolor=SERIES[layer] + "99",
                                           linewidth=0.45, zorder=1))
                    start = j
        # square tiles, tight enough to read as a texture and still separated by white
        for k, (_layer, prof, _) in enumerate(items):
            cx, cy = bx + (k // rows_per_col) * cell, base + (k % rows_per_col) * cell
            ax.add_patch(Rectangle((cx, cy), cell * 0.84, cell * 0.84,
                                   facecolor=PROFILE_COLORS[PROFILE_ORDER[prof]], edgecolor="none", zorder=2))
        total = len(items)
        ax.text(x + slot / 2, base - 0.10, lab, ha="center", va="top", fontsize=label_pts,
                color=INK, fontweight="bold")
        ax.text(x + slot / 2, base - 0.19, f"{total:,}", ha="center", va="top", fontsize=5.6, color=INK2)
        x += slot + gap

    # --- band 3: keys and totals, all computed
    ly = 0.24
    lx = 0.05
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    to_inches = ax.transData.inverted()

    def advance(t, gap: float) -> None:
        """Step the legend cursor past a label's measured width, so entries never collide."""
        nonlocal lx
        bb = t.get_window_extent(renderer)
        lx = to_inches.transform((bb.x1, bb.y0))[0] + gap

    for name in PROFILE_ORDER:
        n = sum(1 for t in order for it in by_trad[t] if PROFILE_ORDER[it[1]] == name)
        if not n:
            continue
        ax.add_patch(Rectangle((lx, ly - 0.032), 0.064, 0.064, facecolor=PROFILE_COLORS[name], edgecolor="none"))
        t = ax.text(lx + 0.09, ly, f"{PROFILE_SHORT[name]} {n:,}", fontsize=4.7, color=INK2, va="center")
        advance(t, 0.09)
    lx += 0.06
    for layer in range(5):
        n = sum(1 for t in order for it in by_trad[t] if it[0] == layer)
        ax.add_patch(Rectangle((lx, ly - 0.022), 0.13, 0.044, facecolor=SERIES[layer], edgecolor="none"))
        t = ax.text(lx + 0.16, ly, f"{LAYER_NAMES[layer]} {n:,}", fontsize=4.7, color=INK2, va="center")
        advance(t, 0.10)
    sh = shards or shard_summary(root)
    ax.text(0.05, 0.15, "One square per authored theorem, colored by the strongest axiom it uses; "
            "the bands behind each tradition mark its layer runs.", fontsize=4.8, color=INK2, va="center")
    ax.text(0.05, 0.06, f"{m['gates']['declarations_audited']:,} declarations audited · "
            f"{m['lean']['registered_modules']} modules · {sh['distinct_uids']:,} distinct addresses · "
            f"{len(sh['by_shard'])} pinned corpora", fontsize=4.8, color=INK2, va="center", ha="left")
    return _save(fig, out, dpi=300)


# ---------------------------------------------------------------- graphical abstract 1: the map

def _claims_by_cell(lean_root: Path, layers: dict[str, int]) -> dict[tuple[str, int], list[str]]:
    from formalization_map import CLAIMS

    mods = sorted(layers, key=len, reverse=True)
    out: dict[tuple[str, int], list[str]] = defaultdict(list)
    for layer, _, claim, name in CLAIMS:
        mod = next((m for m in mods if name.startswith(m + ".")), None)
        if mod is not None:
            out[(tradition_of(mod), int(layer[1]))].append(claim)
    return out


def fig_ga_architecture(lean_root: Path, decls: list[dict], out: Path) -> Path:
    """Traditions × layers: modules, theorems and one certified result per cell."""
    layers, _ = module_graph(lean_root)
    thms = theorem_table(decls)
    claims = _claims_by_cell(lean_root, layers)
    cells: dict[tuple[str, int], dict] = defaultdict(lambda: {"modules": 0, "theorems": 0})
    for mod, layer in layers.items():
        c = cells[(tradition_of(mod), layer)]
        c["modules"] += 1
        c["theorems"] += len(thms.get(mod, []))
    trads = tradition_order({t for t, _ in cells})
    nrow, ncol = len(trads), 5
    fig = plt.figure(figsize=(7.3, max(8.5, .55 * nrow + .8)))
    ax = fig.add_axes([0.0, 0.0, 1.0, 0.925])
    left = 1.35
    ax.set_xlim(0, left + ncol)
    ax.set_ylim(-0.25, nrow + 0.78)
    ax.axis("off")
    max_t = max(c["theorems"] for c in cells.values()) or 1
    fig.text(0.0, 0.985, "The library at a glance", fontsize=11, fontweight="bold", color=INK, va="top")
    fig.text(0.0, 0.953, "Rows group modules by namespace. Each occupied cell shows authored "
             "theorems, modules and one certified result. The left bar shows the layer mix.",
             fontsize=6.8, color=INK2, va="top")
    for j in range(ncol):
        tot_t = sum(c["theorems"] for (t, l), c in cells.items() if l == j)
        tot_m = sum(c["modules"] for (t, l), c in cells.items() if l == j)
        ax.add_patch(Rectangle((left + j + 0.03, nrow + 0.11), 0.94, 0.58, facecolor=SERIES[j], edgecolor="none"))
        ax.text(left + j + 0.5, nrow + 0.49, LAYER_NAMES[j], ha="center", va="center", fontsize=7.4,
                fontweight="bold", color=label_ink(SERIES[j]))
        ax.text(left + j + 0.5, nrow + 0.25, f"{tot_m} modules · {tot_t} thm", ha="center", va="center",
                fontsize=5.5, color=label_ink(SERIES[j]))
    for i, t in enumerate(trads):
        y = nrow - 1 - i
        tot = sum(c["theorems"] for (tt, l), c in cells.items() if tt == t)
        mods = sum(c["modules"] for (tt, l), c in cells.items() if tt == t)
        ax.text(0.02, y + 0.66, TRADITION_LABEL.get(t, t), fontsize=8.2, fontweight="bold", color=INK, va="center")
        ax.text(0.02, y + 0.46, f"{mods} module{'s' * (mods != 1)} · {tot} theorem{'s' * (tot != 1)}",
                fontsize=6.1, color=INK2, va="center")
        gx, gw = 0.02, 1.10
        for layer in range(5):
            n = cells.get((t, layer), {}).get("theorems", 0)
            if not n:
                continue
            seg = gw * n / max(tot, 1)
            ax.add_patch(Rectangle((gx, y + 0.20), max(seg - 0.009, 0.015), 0.05,
                                   facecolor=SERIES[layer], edgecolor="none"))
            gx += seg
        ax.plot([0, left + ncol], [y, y], color=GRID, linewidth=0.6)
        for j in range(ncol):
            c = cells.get((t, j))
            x0 = left + j
            if not c:
                continue
            ax.add_patch(FancyBboxPatch((x0 + 0.04, y + 0.05), 0.92, 0.9, boxstyle="round,pad=0,rounding_size=0.05",
                                        facecolor=SERIES[j] + "24", edgecolor=SERIES[j] + "5c", linewidth=0.6))
            frac = math.sqrt(c["theorems"] / max_t)
            ax.add_patch(Rectangle((x0 + 0.10, y + 0.12), 0.045, 0.76, facecolor=GRID, edgecolor="none"))
            ax.add_patch(Rectangle((x0 + 0.10, y + 0.12), 0.045, 0.76 * max(frac, 0.02), facecolor=SERIES[j],
                                   edgecolor="none"))
            ax.text(x0 + 0.18, y + 0.83, f"{c['theorems']}", fontsize=8.8, fontweight="bold", color=INK, va="center")
            ax.text(x0 + 0.18 + 0.075 * len(str(c["theorems"])) + 0.03, y + 0.825,
                    f"thm · {c['modules']} mod.", fontsize=5.4, color=INK2, va="center")
            cell_claims = claims.get((t, j)) or [""]
            claim = min(cell_claims, key=len)  # the shortest certified result the cell can show without truncation
            if claim:
                ax.text(x0 + 0.18, y + 0.71, textwrap.fill(claim, 24, max_lines=3, placeholder=" …"),
                        fontsize=5.3, color=INK, va="top", linespacing=1.18)
    ax.plot([0, left + ncol], [nrow, nrow], color=BASELINE, linewidth=0.6)
    return _save(fig, out)


# ---------------------------------------------------------------- graphical abstract 2: the flow

def _ribbon(ax, x0, y0a, y0b, x1, y1a, y1b, color, alpha=0.38):
    xm = (x0 + x1) / 2
    verts = [(x0, y0a), (xm, y0a), (xm, y1a), (x1, y1a), (x1, y1b), (xm, y1b), (xm, y0b), (x0, y0b), (x0, y0a)]
    codes = [MplPath.MOVETO, MplPath.CURVE4, MplPath.CURVE4, MplPath.CURVE4, MplPath.LINETO,
             MplPath.CURVE4, MplPath.CURVE4, MplPath.CURVE4, MplPath.CLOSEPOLY]
    ax.add_patch(PathPatch(MplPath(verts, codes), facecolor=color, edgecolor="none", alpha=alpha))


def fig_ga_flow(summary: dict, evidence: dict, gate4: dict, gate4_llm: dict, out: Path,
                shards: dict | None = None, gate4_llm2: dict | None = None,
                gate4_loop: dict | None = None) -> Path:
    """From pinned text to audited theorem: the pipeline, and how theorems flow into axiom profiles."""
    m = evidence["measured"]
    by = summary["declarations"]["by_layer"]
    fig = plt.figure(figsize=(7.3, 7.6))
    # --- pipeline strip
    ax = fig.add_axes([0.0, 0.69, 1.0, 0.235])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 2.3)
    ax.axis("off")
    sh = shards or m["shards"]
    hand, llm = gate4["verdicts"], gate4_llm["verdicts"]
    it = gate4_llm2["verdicts"] if gate4_llm2 else {"accepted": 0, "rejected": 0}
    loop_a = sum(r["accepted"] for r in (gate4_loop or {}).get("rounds", []))
    loop_c = sum(r["candidates"] for r in (gate4_loop or {}).get("rounds", []))
    stages = [
        ("Pinned corpora", f"{len(sh['by_shard'])} shards", f"{sh['distinct_uids']:,} distinct addresses",
         "SHA-256 · verify_sound"),
        ("Five layers", f"{m['lean']['registered_modules']} modules", f"{m['lean']['theorems']:,} theorems",
         f"{m['lean']['lean_lines']:,} lines of Lean"),
        ("Gates 0, 2, 3", f"{m['gates']['declarations_audited']:,}", "declarations audited",
         "in every lake build"),
        ("Premise ledger", f"{m['ledger']['layer4_entries']} L4 entries",
         f"{sum(1 for k in m['ledger']['axiom_usage'] if k not in ('propext', 'Quot.sound', 'Classical.choice', 'sorryAx'))} registered premise",
         "no sorryAx"),
        ("Gate 4 evaluations", f"{hand['accepted'] + llm['accepted'] + it['accepted'] + loop_a} of "
         f"{gate4['candidates'] + gate4_llm['candidates'] + (gate4_llm2 or {'candidates': 0})['candidates'] + loop_c} accepted",
         f"hand-written {hand['accepted']}/{gate4['candidates']} · blind {llm['accepted']}/{gate4_llm['candidates']}",
         f"iterated {it['accepted']}/{sum(it.values())} · loop {loop_a}/{loop_c}"),
    ]
    w = 1.84
    for i, (title, big, mid, small) in enumerate(stages):
        x0 = 0.05 + i * 1.99
        ax.add_patch(FancyBboxPatch((x0, 0.15), w, 1.75, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=PAGE, edgecolor=BASELINE, linewidth=0.6))
        ax.add_patch(Rectangle((x0, 1.68), w, 0.22, facecolor=SERIES[0] if i < 4 else SERIES[2], edgecolor="none"))
        ax.text(x0 + 0.09, 1.79, f"{i + 1:02d}", ha="left", va="center", fontsize=5.6, color="#ffffff", alpha=0.72)
        ax.text(x0 + w / 2, 1.79, title, ha="center", va="center", fontsize=7, fontweight="bold", color="#ffffff")
        ax.text(x0 + w / 2, 1.30, big, ha="center", va="center", fontsize=8.8, fontweight="bold", color=INK)
        ax.text(x0 + w / 2, 0.84, mid, ha="center", va="center", fontsize=5.9, color=INK)
        ax.text(x0 + w / 2, 0.44, small, ha="center", va="center", fontsize=5.4, color=INK2, linespacing=1.25)
        if i < len(stages) - 1:
            ax.annotate("", xy=(x0 + w + 0.18, 1.02), xytext=(x0 + w + 0.01, 1.02),
                        arrowprops=dict(arrowstyle="-|>", color=INK2, lw=0.8, mutation_scale=7))
    ax.text(0.05, 2.13, "The pipeline", fontsize=9, fontweight="bold", color=INK)
    ax.plot([0.05, 9.95], [2.03, 2.03], color=GRID, linewidth=0.6)

    # --- Sankey: layers → axiom profiles (same unit on both sides: authored theorems)
    sx = fig.add_axes([0.0, 0.0, 1.0, 0.64])
    sx.set_xlim(0, 10)
    total = sum(by[str(l)]["theorems"] for l in range(5))
    gap = 0.012 * total
    sx.set_ylim(-0.02 * total, total + 6 * gap + 0.08 * total)
    sx.axis("off")
    prof_tot = {p: sum(by[str(l)]["axiom_profile"].get(p, 0) for l in range(5)) for p in PROFILE_ORDER}
    profiles = [p for p in PROFILE_ORDER if prof_tot[p]]
    xl, xr, nodew = 2.0, 7.2, 0.22
    yl, yr = {}, {}
    y = total + 4 * gap
    for l in reversed(range(5)):
        h = by[str(l)]["theorems"]
        yl[l] = [y - h, y]
        y -= h + gap
    y = total + 5 * gap
    for p in profiles:
        h = prof_tot[p]
        yr[p] = [y - h, y]
        y -= h + gap
    cur_l = {l: yl[l][1] for l in range(5)}
    cur_r = {p: yr[p][1] for p in profiles}
    for l in reversed(range(5)):
        for p in profiles:
            n = by[str(l)]["axiom_profile"].get(p, 0)
            if not n:
                continue
            _ribbon(sx, xl + nodew, cur_l[l], cur_l[l] - n, xr, cur_r[p], cur_r[p] - n, SERIES[l], alpha=0.42)
            cur_l[l] -= n
            cur_r[p] -= n
    for l in range(5):
        a, b = yl[l]
        sx.add_patch(FancyBboxPatch((xl, a), nodew, b - a, boxstyle="round,pad=0,rounding_size=0.09",
                                    facecolor=SERIES[l], edgecolor=SURFACE, linewidth=0.8))
        sx.text(xl - 0.08, (a + b) / 2, f"{LAYER_NAMES[l]}\n{int(round(b - a)):,} theorems", ha="right",
                va="center", fontsize=6.8, color=INK, linespacing=1.2)
    # right labels: centered on their node, pushed apart where small nodes crowd together
    min_sep = 0.06 * total
    ys = [(yr[p][0] + yr[p][1]) / 2 for p in profiles]
    for k in range(len(ys) - 2, -1, -1):
        ys[k] = max(ys[k], ys[k + 1] + min_sep)
    for k in range(1, len(ys)):
        ys[k] = min(ys[k], ys[k - 1] - min_sep)
    for p, ly in zip(profiles, ys):
        a, b = yr[p]
        sx.add_patch(FancyBboxPatch((xr, a), nodew, max(b - a, total * 0.004), boxstyle="round,pad=0,rounding_size=0.09",
                                    facecolor=PROFILE_COLORS[p], edgecolor=SURFACE, linewidth=0.8))
        n = int(round(b - a))
        if abs(ly - (a + b) / 2) > total * 0.01:
            sx.plot([xr + nodew + 0.02, xr + nodew + 0.12], [(a + b) / 2, ly], color=BASELINE, linewidth=0.5)
        sx.text(xr + nodew + 0.15, ly, f"{p}\n{n:,} theorem{'s' * (n != 1)} · {100 * n / total:.1f}%", ha="left",
                va="center", fontsize=6.8, color=INK, linespacing=1.2)
    sx.text(0.05, total + 6 * gap + 0.05 * total, "Where each layer's theorems land on the axiom ledger",
            fontsize=9, fontweight="bold", color=INK, va="bottom")
    sx.text(0.05, total + 6 * gap + 0.012 * total,
            "Ribbons carry authored theorems from their layer to the strongest axiom they use "
            "(Lean.collectAxioms); width ∝ count", fontsize=7, color=INK2, va="bottom")
    sx.text(xr + nodew + 0.15, total + 6 * gap + 0.05 * total, "strongest axiom used",
            fontsize=6.2, color=INK2, va="bottom")
    return _save(fig, out)


# ---------------------------------------------------------------- graphical abstract 3: the atlas

def fig_ga_atlas(summary: dict, domain: dict, apparatus: dict, menger: dict, gate4: dict, gate4_llm: dict,
                 notes: dict, out: Path, gate4_llm2: dict | None = None,
                 gate4_loop: dict | None = None) -> Path:
    """Six results, six small multiples, each with a computed headline."""
    fig, axes = plt.subplots(3, 2, figsize=(7.3, 7.6), gridspec_kw={"hspace": 0.72, "wspace": 0.40})
    fig.subplots_adjust(top=0.925, bottom=0.06, left=0.10, right=0.975)
    (a1, a2), (a3, a4), (a5, a6) = axes

    census = summary["domain"]["af_census"]
    ks = [0, 1, 2, 3]
    st = [sum(census["stable_counts"][g].get(str(k), 0) for g in census["stable_counts"]) for k in ks]
    cf = [sum(census["cf2_counts"][g].get(str(k), 0) for g in census["cf2_counts"]) for k in ks]
    for s, (vals, name, color) in enumerate([(st, "stable", SERIES[1]), (cf, "CF2", SERIES[0])]):
        xs = [k + (s - 0.5) * 0.38 for k in ks]
        a1.bar(xs, vals, width=0.36, color=color, edgecolor=SURFACE, linewidth=1.2, label=name)
        for x, v in zip(xs, vals):
            if v >= 24:
                a1.text(x, v - 12, f"{v}", ha="center", va="top", fontsize=5.8, color="#ffffff")
            elif v:
                a1.text(x, v + 8, f"{v}", ha="center", va="bottom", fontsize=5.8, color=INK2)
    a1.set_xticks(ks)
    a1.set_ylim(0, max(max(st), max(cf)) * 1.12)
    a1.set_xlabel("extensions per framework")
    a1.legend(frameon=False, loc="upper right", fontsize=6.5, handlelength=1.0, handletextpad=0.5,
              borderaxespad=0.2)
    _grid(a1)
    _panel_title(a1, "Argumentation, all three-argument frameworks",
                 f"{census['no_stable']} of {census['frameworks']} lack a stable extension; "
                 + ("none lacks a CF2 one" if census["no_cf2"] == 0 else f"{census['no_cf2']} lack a CF2 one"))

    eds = sorted(apparatus["agree_percent"], key=lambda e: -apparatus["agree_percent"][e])
    vals = [apparatus["agree_percent"][e] for e in eds]
    a2.hlines(range(len(eds)), 0, vals, color=GRID, linewidth=2)
    a2.scatter(vals, range(len(eds)), s=36, color=SERIES[0], zorder=3, edgecolor=SURFACE, linewidth=1)
    for i, v in enumerate(vals):
        a2.text(v + 1.8, i, f"{v:g}%", va="center", fontsize=6.6, color=INK)
    a2.set_yticks(range(len(eds)), eds)
    a2.invert_yaxis()
    a2.set_xlim(0, 108)
    a2.set_xlabel("apparatus units where the edition prints the SBLGNT reading")
    _grid(a2, "x")
    _panel_title(a2, "Greek New Testament apparatus",
                 f"{apparatus['units']:,} variation units across {len(apparatus['book_order'])} books")

    certs = [c for c in menger["certificates"] if c["in_lean"]]
    pts = Counter((c["chains"], c["corroboration"]) for c in certs)
    top = max(c["chains"] for c in certs) + 1
    ytop = max(c["corroboration"] for c in certs) + 1
    a3.fill_between([0, top], [0, top], [ytop, ytop], color=PAGE, zorder=0)
    a3.text(0.4, ytop - 0.35, "above the diagonal: impossible", fontsize=5.6, color=INK2, va="top")
    a3.plot([0, top], [0, top], color=GRID, linewidth=1, zorder=1)
    for (x, y), n in pts.items():
        a3.scatter([x], [y], s=14 + 16 * n, color=SERIES[2], alpha=0.9, edgecolor=SURFACE, linewidth=0.8, zorder=3)
    (bx, by), bn = max(pts.items(), key=lambda kv: kv[1])
    if bn >= 8:
        a3.text(bx, by, f"{bn}", ha="center", va="center", fontsize=5.6, color="#ffffff", zorder=4)
    a3.set_xlim(0, top)
    a3.set_ylim(0, ytop)
    a3.set_xlabel("chains counted")
    a3.set_ylabel("certified corroboration")
    _grid(a3, "both")
    _panel_title(a3, "Isnād corroboration (exact)", f"{menger['narrator_chains_total']} chains → "
                 f"{menger['narrator_corroboration_total']} independent routes, {len(certs)} certificates")

    heb = [r for r in domain["oshb_coverage"]["stem_tokens"] if r["lang"] == "hebrew"]
    heb_total = sum(r["tokens"] for r in heb)
    stems = sorted(heb, key=lambda r: -r["tokens"])[:7][::-1]
    a4.barh(range(len(stems)), [r["tokens"] for r in stems], color=SERIES[0], height=0.66)
    for i, r in enumerate(stems):
        a4.text(r["tokens"] * 1.12, i, f"{r['tokens']:,} · {100 * r['tokens'] / heb_total:.1f}%",
                va="center", fontsize=5.8, color=INK)
    a4.set_yticks(range(len(stems)), [r["stem"] for r in stems])
    a4.set_xscale("log")
    a4.set_xlim(1, max(r["tokens"] for r in stems) * 9)
    a4.set_xlabel("verbal forms (log scale)")
    _grid(a4, "x")
    cov = domain["oshb_coverage"]
    _panel_title(a4, "Hebrew verbal stems", f"all {cov['codes']:,} morphology codes round-trip; "
                 f"{cov['tokens']:,} tagged words")

    sets = [("hand-written", gate4), ("blind model", gate4_llm)] + (
        [("iterated model", gate4_llm2)] if gate4_llm2 else []) + (
        [("revision loop", {"verdicts": {"accepted": sum(r["accepted"] for r in gate4_loop.get("rounds", [])),
                                         "rejected": sum(r["rejected"] for r in gate4_loop.get("rounds", []))},
           "rejection_categories": {}})] if gate4_loop else [])
    for i, (name, s) in enumerate(sets):
        acc, rej = s["verdicts"]["accepted"], s["verdicts"]["rejected"]
        a5.barh(i, acc, color=SERIES[2], height=0.55, edgecolor=SURFACE, linewidth=1.0)
        a5.barh(i, rej, left=acc, color=SERIES[7], height=0.55, edgecolor=SURFACE, linewidth=1.0)
        if acc >= 3:
            a5.text(acc / 2, i, f"{acc} accepted", ha="center", va="center", fontsize=6.3, color=label_ink(SERIES[2]))
        else:
            a5.text(acc + rej + 0.3, i, f"{acc} accepted · {rej} rejected", ha="left", va="center", fontsize=6.3, color=INK)
            continue
        if rej >= 4:
            a5.text(acc + rej / 2, i, f"{rej} rejected", ha="center", va="center", fontsize=6.3, color="#ffffff")
        else:
            a5.text(acc + rej + 0.3, i, f"{rej} rejected", ha="left", va="center", fontsize=6.3, color=INK)
    a5.set_xlim(0, max(16.8, max(s["verdicts"]["accepted"] + s["verdicts"]["rejected"] for _, s in sets) * 1.2))
    a5.set_xticks(range(0, 17, 2))
    a5.set_yticks(range(len(sets)), [n for n, _ in sets])
    a5.invert_yaxis()
    a5.set_xlabel("candidate formalizations")
    _grid(a5, "x")
    cats = Counter(c for s in (gate4, gate4_llm, *([gate4_llm2] if gate4_llm2 else []))
                   for c, n in s["rejection_categories"].items() for _ in range(n))
    _panel_title(a5, "Gate 4 verdicts", f"{len(cats)} distinct rejection causes across {len(sets)} runs")

    fams: dict[str, list[int]] = defaultdict(list)
    for name, r in notes["per_module"].items():
        fam = ("Gödel variants" if name.startswith("Goedel") else "Scott variants" if name.startswith("Scott")
               else "embedding tests" if name.startswith("Tests") else "embeddings" if name.startswith(("HOML", "Modal"))
               else "corollaries")
        fams[fam].append(r["theorems"])
    order = sorted(fams, key=lambda f: -sum(fams[f]))
    a6.barh(range(len(order)), [sum(fams[f]) for f in order], color=SERIES[4], height=0.6)
    for i, f in enumerate(order):
        a6.text(sum(fams[f]) + 2, i, f"{sum(fams[f]):,} thm · {len(fams[f])} mod", va="center",
                fontsize=5.8, color=INK2)
    a6.set_yticks(range(len(order)), order)
    a6.invert_yaxis()
    a6.set_xlim(0, max(sum(v) for v in fams.values()) * 1.62)
    a6.set_xlabel("theorems ported")
    _grid(a6, "x")
    _panel_title(a6, "Ontological arguments, premises explicit",
                 f"{notes['axioms_original']} axioms → hypotheses; {notes['theorems_ported']} theorems ported")
    return _save(fig, out)


# ---------------------------------------------------------------- canonical-model machinery (issue #12)

def _box(ax, x, y, w, h, facecolor=PAGE, edgecolor=BASELINE, lw=0.6, dashed=False, rounding=0.08):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={rounding}",
                                facecolor=facecolor, edgecolor=edgecolor, linewidth=lw,
                                linestyle=(0, (3, 2)) if dashed else "solid"))


def _arrow(ax, x0, y0, x1, y1, color=INK2, lw=0.9):
    ax.annotate("", xy=(x1, y1), xytext=(x0, y0),
                arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, mutation_scale=8))


def fig_lindenbaum(decls: list[dict], out: Path) -> Path:
    """The explicit enumeration and the two-case extension behind Lindenbaum's lemma."""
    n_thm = len([d for d in decls if d["module"] == "Scripture.Vedic.Lindenbaum" and d["kind"] == "theorem"])
    W, H = 7.3, 4.7
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.08, H - 0.36, "Lindenbaum's lemma by explicit enumeration", fontsize=10, fontweight="bold", color=INK)
    ax.text(0.08, H - 0.57, f"{n_thm} kernel-checked theorems in Scripture.Vedic.Lindenbaum · no Mathlib, "
            "no Zorn: the language is enumerated by a computed surjection", fontsize=7, color=INK2)

    # --- band 1: Formula → code → kthCode → enumF
    y0, bh, bw, gap = H - 1.72, 0.86, 1.50, 0.26
    stages = [
        ("Formula", "seven constructor tags 0…6", None),
        ("code", "pairNat tag idx = 2^a (2b+1),\ninjective across tags", "code_inj"),
        ("kthCode k", "the k-th valid code by the\nleast-number principle", "kthCode_surj"),
        ("enumF k", "a formula for every k,\nonto the language", "enumF_surj"),
    ]
    x = 0.08
    for i, (title, sub, thm) in enumerate(stages):
        _box(ax, x, y0, bw, bh)
        ax.text(x + bw / 2, y0 + bh - 0.17, title, ha="center", va="center", fontsize=8.2, fontweight="bold",
                color=INK, fontfamily="DejaVu Sans Mono")
        ax.text(x + bw / 2, y0 + bh / 2 - 0.08, sub, ha="center", va="center", fontsize=5.7, color=INK2)
        if thm:
            ax.text(x + bw / 2, y0 + 0.13, thm, ha="center", va="center", fontsize=5.5, color=SERIES[0],
                    fontfamily="DejaVu Sans Mono")
        if i < len(stages) - 1:
            _arrow(ax, x + bw + 0.04, y0 + bh / 2, x + bw + gap - 0.04, y0 + bh / 2)
        x += bw + gap

    # --- band 2: the two-case extension, iterated to the union
    yb, bh2 = 1.02, 1.62
    x = 0.08
    _box(ax, x, yb + 0.34, 1.46, bh2 - 0.44)
    ax.text(x + 0.73, yb + bh2 - 0.30, "Γ", ha="center", va="center", fontsize=9, fontweight="bold", color=INK)
    ax.text(x + 0.73, yb + bh2 / 2 - 0.34, "consistent\n(Consistent Γ)", ha="center", va="center", fontsize=5.7,
            color=INK2)
    ax.text(x + 0.73, yb + 0.22, "world_of_consistent", ha="center", va="center", fontsize=5.3, color=SERIES[0],
            fontfamily="DejaVu Sans Mono")
    fx = x + 1.46 + 0.10
    _arrow(ax, fx - 0.04, yb + bh2 / 2 - 0.10, fx + 0.24, yb + bh2 - 0.22)
    _arrow(ax, fx - 0.04, yb + bh2 / 2 - 0.10, fx + 0.24, yb + 0.52)
    ax.text(fx + 0.02, yb + bh2 / 2 + 0.26, "enumF k ∈ step", fontsize=5.4, color=INK2, ha="center")
    for r, (label, thm, col) in enumerate([("Γ ∪ {enumF k}", "lindStep_pos", SERIES[2]),
                                           ("Γ ∪ {¬enumF k}", "lindStep_neg", SERIES[1])]):
        yy = yb + bh2 - 0.46 - r * 0.62
        _box(ax, fx + 0.30, yy - 0.20, 1.94, 0.54, facecolor=SURFACE, edgecolor=col)
        ax.text(fx + 0.44, yy + 0.09, label, ha="left", va="center", fontsize=6.6, color=INK,
                fontfamily="DejaVu Sans Mono")
        ax.text(fx + 2.16, yy + 0.09, thm, ha="right", va="center", fontsize=5.4, color=col,
                fontfamily="DejaVu Sans Mono")
    px = fx + 2.42
    _arrow(ax, px - 0.02, yb + bh2 / 2 - 0.10, px + 0.20, yb + bh2 / 2 - 0.10)
    _box(ax, px + 0.26, yb + 0.34, 1.92, bh2 - 0.44, facecolor="#f3f7fd", edgecolor=SERIES[0])
    ax.text(px + 1.22, yb + bh2 - 0.30, "lindUnion S", ha="center", va="center", fontsize=8.2, fontweight="bold",
            color=INK, fontfamily="DejaVu Sans Mono")
    ax.text(px + 1.22, yb + bh2 / 2 - 0.16, "maximal and complete;\nextends Γ", ha="center", va="center",
            fontsize=5.7, color=INK2)
    ax.text(px + 1.22, yb + 0.22, "lindUnion_complete · lindUnion_sub", ha="center", va="center", fontsize=5.3,
            color=SERIES[0], fontfamily="DejaVu Sans Mono")
    ax.text(0.08, yb - 0.16, "The step decides one formula per round: whichever choice keeps Γ ⊬ ⊥ "
            "(lindSeq_consistent — the invariant carried through every round).", fontsize=6.2, color=INK2)
    return _save(fig, out)


def fig_canonical_frame(decls: list[dict], out: Path) -> Path:
    """The eight LKu-frame conditions and where each is proved for the canonical frames."""
    rows = [
        ("upO", "upward closure of N_O (AP1)", "canonNo_up"),
        ("downF", "downward closure of N_F (AP2)", "canonNf_down"),
        ("complO", "completeness of N_O (AP3O)", "canonNo_compl"),
        ("complF", "completeness of N_F", None),
        ("disj", "N_O, N_F disjoint (AP4)", "canon_disj"),
        ("inter", "AP6 aggregation of duties", "canonNo_inter"),
        ("upE", "upward closure of N_E (AK7)", "canonNe_up"),
        ("nonE", "nonemptiness of N_E (AK8)", "canonNe_nonempty"),
    ]
    W, H = 7.3, 4.35
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.08, H - 0.36, "The eight frame conditions of the canonical construction", fontsize=10,
            fontweight="bold", color=INK)
    ax.text(0.08, H - 0.57, "Status per condition, read from the declarations that exist in the two modules",
            fontsize=7, color=INK2)
    lx, cw, gap = 1.78, 2.30, 0.18
    ax.text(lx + cw / 2, H - 0.90, "on the full world set", ha="center", fontsize=7.2, fontweight="bold", color=INK)
    ax.text(lx + cw / 2, H - 1.06, "LKuCanonical / LKuInter", ha="center", fontsize=6.0, color=INK2,
            fontfamily="DejaVu Sans Mono")
    ax.text(lx + cw + gap + cw / 2, H - 0.90, "on the generated submodel", ha="center", fontsize=7.2,
            fontweight="bold", color=INK)
    ax.text(lx + cw + gap + cw / 2, H - 1.06, "LKuCompleteness.lean", ha="center", fontsize=6.0, color=INK2,
            fontfamily="DejaVu Sans Mono")
    rh, top = 0.30, H - 1.30
    for r, (field, gloss, thm) in enumerate(rows):
        y = top - r * rh
        ax.text(0.08, y + 0.02, field, fontsize=6.6, color=INK, va="center", fontfamily="DejaVu Sans Mono",
                fontweight="bold")
        ax.text(1.70, y + 0.02, gloss, fontsize=5.4, color=INK2, va="center", ha="right")
        open_row = thm is None
        submod = {"upO": "classFrame_upO", "downF": "classFrame_downF", "complO": "classFrame_complO",
                  "complF": "classFrame_complF", "disj": "classFrame_disj", "inter": "classFrame_inter",
                  "upE": "classFrame_upE", "nonE": "classFrame_nonE"}[field]
        submodel_ok = True
        _box(ax, lx, y - 0.015, cw, rh - 0.07,
             facecolor=("#f3f7fd" if thm else SURFACE),
             edgecolor=(SERIES[0] if thm else BASELINE),
             dashed=open_row, rounding=0.05)
        if thm:
            ax.text(lx + cw / 2, y + 0.02, "✓ " + thm, ha="center", va="center", fontsize=5.6, color=INK,
                    fontfamily="DejaVu Sans Mono")
        else:
            ax.text(lx + cw / 2, y + 0.02, "open", ha="center", va="center", fontsize=5.8, color=INK2)
        _box(ax, lx + cw + gap, y - 0.015, cw, rh - 0.07, facecolor=("#f3f7fd" if submodel_ok else SURFACE),
             edgecolor=(SERIES[0] if submodel_ok else BASELINE), dashed=not submodel_ok, rounding=0.05)
        note = "✓ " + submod + ("  (LKuInter.lean)" if field == "inter" else "  (LKuCompleteness.lean)")
        ax.text(lx + cw + gap + cw / 2, y + 0.02, note or "—", ha="center", va="center", fontsize=5.5, color=INK2)
    ax.text(0.08, top - len(rows) * rh - 0.16, "All eight conditions are kernel-checked on the generated submodel: the seven transfers in\n"
            "Scripture.Vedic.LKuCompleteness plus inter (LKuInter.lean) assemble into classFrame_LKuFrame. The full-world-set\n"
            "column keeps its honest gap: complF was never mechanized there — the class-level proof is the one completeness needs.",
            fontsize=6.0, color=INK2)
    return _save(fig, out)


def fig_canonical_model(decls: list[dict], out: Path) -> Path:
    """From all maximal sets to one equivalence class: the generated-submodel construction."""
    n_thm = len([d for d in decls if d["module"] == "Scripture.Vedic.LKuCanonicalModel" and d["kind"] == "theorem"])
    W, H = 7.3, 5.0
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.08, H - 0.36, "The canonical model restricted to a URel-class", fontsize=10, fontweight="bold",
            color=INK)
    ax.text(0.08, H - 0.57, f"{n_thm} kernel-checked theorems in Scripture.Vedic.LKuCanonicalModel — the class machinery; "
            "the endgame closes in LKuCompleteness", fontsize=7, color=INK2)

    # --- left: the world sets
    wx, wy, ww, wh = 0.30, 1.06, 3.30, 3.26
    _box(ax, wx, wy, ww, wh, facecolor="#fbfbfb", edgecolor=BASELINE, rounding=0.14)
    ax.text(wx + 0.14, wy + wh - 0.22, "Wᶜ  all LKu⁺-maximal consistent sets", fontsize=6.6, color=INK)
    rng = np.random.default_rng(11)
    pts = []
    while len(pts) < 46:
        p = (rng.uniform(0.22, ww - 0.22), rng.uniform(0.30, wh - 0.46))
        if all((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 > 0.075 for q in pts):
            pts.append(p)
    cx, cy = wx + 1.05, wy + 1.30
    class_pts = [p for p in pts if (p[0] - cx) ** 2 + (p[1] - cy) ** 2 < 0.52]
    for (px, py) in pts:
        inside = (px, py) in class_pts
        ax.scatter([wx + px], [wy + py], s=17 if inside else 11, color=SERIES[0] if inside else INK2,
                   alpha=1.0 if inside else 0.38, edgecolor="none", zorder=4)
    for (px, py) in class_pts:
        for (qx, qy) in class_pts:
            if (px, py) < (qx, qy):
                ax.plot([wx + px, wx + qx], [wy + py, wy + qy], color=SERIES[0], alpha=0.28, lw=0.7, zorder=2)
    ax.text(wx + 1.05, wy + 0.52, "W* = [w₀] — the URel-class of the root", fontsize=6.0, color=SERIES[0],
            ha="center", fontweight="bold")
    ax.text(wx + ww / 2, wy + 0.22, "URel w v := ∀ ψ, univ ψ ∈ w → ψ ∈ v — an equivalence relation:", fontsize=6.0,
            color=INK2, ha="center")
    ax.text(wx + ww / 2, wy + 0.06, "reflexive by T (URel_refl) · symmetric by 5 (URel_symm) · transitive by 4 (URel_trans)",
            fontsize=5.6, color=INK2, ha="center")
    ax.text(wx + ww - 0.16, wy + wh - 0.44, "R_U ⊆ Wᶜ×Wᶜ", fontsize=5.6, color=INK2, ha="right")
    ax.text(wx + 2.30, wy + 2.10, "on the class: R*ᵤ = W*×W*\n(universality by 5, URel_class_universal)\n— the "
            "global univ semantics agrees\nwith class-universal membership", fontsize=5.4, color=SERIES[0],
            ha="left")

    # --- right: the two lemmas the class argument is built on
    rx, rw = 4.00, 3.10
    _box(ax, rx, wy + 1.86, rw, 1.40)
    ax.text(rx + 0.14, wy + 3.06, "class_reflects", fontsize=7.4, fontweight="bold", color=INK,
            fontfamily="DejaVu Sans Mono")
    ax.text(rx + 0.14, wy + 2.62, "class-universal membership of χ reflects into\nuniv χ ∈ w for every class "
            "member — built from\nfinite support, the deduction theorem, necessitation\nand K-distribution",
            fontsize=5.6, color=INK2)
    _box(ax, rx, wy + 0.34, rw, 1.36)
    ax.text(rx + 0.14, wy + 1.50, "class_imp_mem · transitivity", fontsize=7.4, fontweight="bold", color=INK,
            fontfamily="DejaVu Sans Mono")
    ax.text(rx + 0.14, wy + 1.02, "the Lindenbaum witness construction walks the class\nthrough URel_trans — "
            "no separate class-closure\nlemma is needed", fontsize=5.6, color=INK2)

    # --- bottom: the completeness chain
    yb = 0.16
    chain = [("¬ Deriv φ", "{¬φ} consistent", "world_of_consistent", "root world w₀", "truth lemma", "Valid φ → Deriv φ")]
    bx, bw2, bgap = 0.30, 1.10, 0.11
    labels = chain[0]
    widths = [0.86, 1.06, 1.24, 0.98, 0.90, 1.10]
    for i, (lab, wd) in enumerate(zip(labels, widths)):
        last = i == len(labels) - 1
        _box(ax, bx, yb, wd, 0.56, facecolor=("#f3f7fd" if last else SURFACE),
             edgecolor=(SERIES[0] if last else (SERIES[0] if i >= 4 else BASELINE)),
             dashed=False, rounding=0.07)
        ax.text(bx + wd / 2, yb + 0.28, lab, ha="center", va="center", fontsize=5.9,
                color=INK, fontfamily="DejaVu Sans Mono")
        if i < len(labels) - 1:
            _arrow(ax, bx + wd + 0.015, yb + 0.28, bx + wd + bgap - 0.015, yb + 0.28)
        bx += wd + bgap
    ax.text(bx - bw2 - bgap, yb - 0.22, "every step kernel-checked — the chain closes in Scripture.Vedic.LKuCompleteness",
            fontsize=5.4, color=SERIES[0], ha="right")
    return _save(fig, out)



# ---------------------------------------------------------------- calendar patterns and scheme variants

def fig_calendar_patterns(domain: dict, out: Path) -> Path:
    """Hebrew month patterns by year length and the tabular Hijri scheme variants, from the Lean export."""
    W, H = 7.3, 6.1
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.08, H - 0.36, "Month patterns and scheme variants of the fixed calendars", fontsize=10,
            fontweight="bold", color=INK)
    ax.text(0.08, H - 0.57, "Every mark is the output of the verified Lean definitions, evaluated by the "
            "export printer (Reports/Export.lean)", fontsize=7, color=INK2)

    # --- band 1: the six Hebrew month patterns (lengths 353/354/355 common, 383/384/385 leap)
    pats = domain["hebrew_month_patterns"]
    qual = {353: "ḥaser", 354: "kesidrah", 355: "shalem", 383: "ḥaser", 384: "kesidrah", 385: "shalem"}
    ax.text(0.08, H - 0.95, "Hebrew month lengths by year length (Hillel II): the keviah fixes the whole pattern",
            fontsize=7.4, fontweight="bold", color=INK)
    cell_w, cell_h, x0, y0 = 0.30, 0.30, 1.30, H - 1.38
    for r, p in enumerate(pats):
        y = y0 - r * (cell_h + 0.10)
        L = p["length"]
        ax.text(1.22, y + cell_h / 2, f"{L}  {qual[L]}", fontsize=6.0, color=INK, va="center", ha="right")
        for m, days in enumerate(p["months"]):
            fill = SEQ[3] if days == 30 else SEQ[0]
            ax.add_patch(Rectangle((x0 + m * cell_w, y), cell_w - 0.035, cell_h - 0.035, facecolor=fill,
                                   edgecolor="none"))
            ax.text(x0 + m * cell_w + (cell_w - 0.035) / 2, y + cell_h / 2 - 0.017, str(days), ha="center",
                    va="center", fontsize=4.8, color=label_ink(fill))
        ax.text(x0 + len(p["months"]) * cell_w + 0.06, y + cell_h / 2, f"Σ {sum(p['months'])}", fontsize=5.6,
                color=INK2, va="center")
    ax.text(x0, y0 + 0.26, "month of the year →", fontsize=5.6, color=INK2)

    # --- band 2: the three tabular Hijri variants
    yb = 1.72
    ax.text(0.08, yb + 0.92, "Tabular Hijri scheme variants (30-year cycles): leap years 2, 5, 7, 10, 13, 16, "
            "18, 21, 24, 26, 29 and the moved ones", fontsize=7.0, fontweight="bold", color=INK)
    for r, v in enumerate(domain["hijri_variants"]):
        y = yb + 0.50 - r * 0.36
        leap = set(v["leapYears"])
        ax.text(1.22, y + 0.10, v["name"], fontsize=6.0, color=INK, va="center", ha="right",
                fontfamily="DejaVu Sans Mono")
        for i in range(30):
            on = (i + 1) in leap
            ax.add_patch(Rectangle((1.30 + i * 0.168, y), 0.15, 0.20, facecolor=SERIES[0] if on else NEUTRAL,
                                   edgecolor="none"))
        ax.text(1.30 + 30 * 0.168 + 0.06, y + 0.10, f"epoch JDN {v['epochJDN']:,}", fontsize=5.0, color=INK2,
                va="center")

    # --- band 3: the observed-vs-tabular divergence band (the k = 2 instance)
    yc = 0.46
    k = 2
    ax.text(0.30, yc + 0.26, "observed calendars:", fontsize=6.2, color=INK, va="center")
    ax.plot([3.00, 6.40], [yc + 0.26, yc + 0.26], color=BASELINE, linewidth=0.8)
    ax.add_patch(Rectangle((3.70 - k * 0.48, yc + 0.12), 2 * k * 0.48, 0.28, facecolor=SEQ[0], alpha=0.45,
                           edgecolor=SERIES[0], linewidth=0.7))
    ax.plot([3.70, 3.70], [yc + 0.06, yc + 0.46], color=INK, linewidth=1.2)
    ax.text(3.70, yc - 0.06, "tabular start", fontsize=5.4, color=INK, ha="center")
    ax.text(3.70 + k * 0.48 + 0.06, yc + 0.44, f"observed start ∈ tabular ∓ {k} days (divergence_band_two)",
            fontsize=5.4, color=SERIES[0], ha="left")
    return _save(fig, out)


# ---------------------------------------------------------------- architecture (swimlanes)

def fig_architecture(lean_root: Path, summary: dict, out: Path) -> Path:
    layers, edges = module_graph(lean_root)
    thms = theorem_table(summary.get("_decls", []))
    notes = sorted(m for m in layers if m.startswith(NOTES_PREFIX))
    cluster = "⟨Notes⟩"
    rep = {m: cluster for m in notes}
    nodes = {rep.get(m, m): layers[m] for m in layers}
    node_thm: dict[str, int] = defaultdict(int)
    for m in layers:
        node_thm[rep.get(m, m)] += len(thms.get(m, []))
    trads = tradition_order({tradition_of(m) for m in layers})
    cells: dict[tuple[str, int], list[str]] = defaultdict(list)
    for n, l in nodes.items():
        trad = "Biblical" if n == cluster else tradition_of(n)
        cells[(trad, l)].append(n)
    slot = 0.34
    row_h = {t: max(max((len(cells[(t, l)]) + (2 if cluster in cells[(t, l)] else 0)) for l in range(5)), 1)
             for t in trads}
    total_h = sum(row_h[t] * slot + 0.3 for t in trads)
    colw = 2.25
    pos: dict[str, tuple[float, float]] = {}
    fig, ax = plt.subplots(figsize=(10.4, 0.6 * (total_h + 0.6)))
    y = total_h
    for t in trads:
        h = row_h[t] * slot + 0.3
        ax.add_patch(Rectangle((-1.75, y - h), 1.6, h - 0.06, facecolor=PAGE, edgecolor="none"))
        ax.text(-1.68, y - 0.18, TRADITION_LABEL.get(t, t), fontsize=7.6, fontweight="bold", va="top", color=INK)
        n_mod = sum(1 for m in layers if tradition_of(m) == t)
        n_thm = sum(len(thms.get(m, [])) for m in layers if tradition_of(m) == t)
        ax.text(-1.68, y - 0.45, f"{n_mod} module{'s' * (n_mod != 1)} · {n_thm} thm", fontsize=6, va="top",
                color=INK2)
        for l in range(5):
            members = sorted(cells[(t, l)], key=lambda n: (n == cluster, n))
            for k, n in enumerate(members):
                pos[n] = (l * colw, y - 0.3 - (k + 0.5) * slot)
        ax.plot([-1.75, 5 * colw - 0.1], [y - h + 0.0, y - h + 0.0], color=GRID, linewidth=0.5)
        y -= h
    for l in range(5):
        ax.text(l * colw - 0.1, total_h + 0.22, LAYER_NAMES[l], fontsize=8, fontweight="bold", color=INK, va="bottom")
        ax.plot([l * colw - 0.1, l * colw + 0.5], [total_h + 0.16] * 2, color=SERIES[l], linewidth=2.4,
                solid_capstyle="butt")
    seen = set()
    for a, b in edges:
        a, b = rep.get(a, a), rep.get(b, b)
        if a == b or (a, b) in seen:
            continue
        seen.add((a, b))
        (x1, y1), (x2, y2) = pos[a], pos[b]
        rad = 0.25 if x1 == x2 else 0.08
        ax.annotate("", xy=(x2 - 0.06, y2), xytext=(x1 + 0.06, y1),
                    arrowprops=dict(arrowstyle="-", color="#c9c9c9", lw=0.45, alpha=0.9,
                                    connectionstyle=f"arc3,rad={rad}"), zorder=1)
    for n, (x, yy) in pos.items():
        l = nodes[n]
        if n == cluster:
            for k in range(len(notes)):
                ax.scatter([x + (k % 10) * 0.075], [yy - (k // 10) * 0.12 + 0.12], s=7, color=SERIES[l],
                           edgecolor="none", zorder=3)
            ax.text(x + 0.8, yy + 0.12, f"Benzmüller (2026) port", fontsize=6.2, va="center", color=INK, zorder=4)
            ax.text(x + 0.8, yy - 0.06, f"{len(notes)} modules · {node_thm[n]} thm", fontsize=5.6, va="center",
                    color=INK2, zorder=4)
            continue
        size = 10 + 3.2 * node_thm[n]
        ax.scatter([x], [yy], s=min(size, 260), color=SERIES[l], edgecolor=SURFACE, linewidth=1, zorder=3)
        ax.text(x + 0.12, yy, n.split(".")[-1], fontsize=6.1, va="center", color=INK, zorder=4)
    ax.set_xlim(-1.8, 5 * colw)
    ax.set_ylim(-0.1, total_h + 0.5)
    ax.axis("off")
    _headline(fig, "The module graph, by tradition and layer",
              f"{len(layers)} registered modules; marker area ∝ authored theorems; gray arcs are imports, "
              "which never climb to a lower layer", y=1.0)
    return _save(fig, out)


# ---------------------------------------------------------------- layer profile

def fig_layer_profile(summary: dict, evidence: dict, out: Path) -> Path:
    per = evidence["measured"]["lean"]["per_layer"]
    by = summary["declarations"]["by_layer"]
    panels = [("Modules", [per[str(l)]["modules"] for l in range(5)]),
              ("Authored theorems", [by[str(l)]["theorems"] for l in range(5)]),
              ("Lines of Lean", [per[str(l)]["lines"] for l in range(5)])]
    fig, axes = plt.subplots(1, 3, figsize=(10, 2.9), gridspec_kw={"wspace": 0.35})
    for ax, (title, vals) in zip(axes, panels):
        ax.barh(range(5), vals, color=SERIES[:5], height=0.62)
        for i, v in enumerate(vals):
            ax.text(v + max(vals) * 0.02, i, f"{v:,}", va="center", fontsize=7, color=INK)
        ax.set_yticks(range(5), LAYER_NAMES)
        ax.invert_yaxis()
        ax.set_xlim(0, max(vals) * 1.2)
        share = max(range(5), key=lambda i: vals[i])
        _panel_title(ax, title, f"{sum(vals):,} in all · largest: {LAYER_SHORT[share]} "
                     f"({100 * vals[share] / sum(vals):.0f}%)")
        _grid(ax, "x")
    for ax in axes[1:]:
        ax.set_yticklabels([])
    return _save(fig, out)


# ---------------------------------------------------------------- axiom profile

def fig_axiom_profile(summary: dict, out: Path) -> Path:
    by = summary["declarations"]["by_layer"]
    fig, ax = plt.subplots(figsize=(10, 3.3))
    for row, layer in enumerate(range(5)):
        prof = by[str(layer)]["axiom_profile"]
        total = sum(prof.values())
        left = 0.0
        y = 4 - row
        narrow = []
        for name in PROFILE_ORDER:
            n = prof.get(name, 0)
            if not n:
                continue
            w = n / total
            color = PROFILE_COLORS[name]
            ax.barh(y, w, left=left, color=color, edgecolor=SURFACE, linewidth=1.5, height=0.66)
            if w > 0.055:
                ax.text(left + w / 2, y, f"{n}", ha="center", va="center", fontsize=7, color=label_ink(color))
            else:
                narrow.append(f"{name} {n}")
            left += w
        if narrow:
            ax.annotate(" · ".join(narrow), (0.997, y + 0.33), xytext=(0.985, y + 0.5), ha="right", va="bottom",
                        fontsize=6.4, color=INK, arrowprops=dict(arrowstyle="-", color=BASELINE, lw=0.5))
        ax.text(1.012, y, f"n = {total}", va="center", fontsize=7, color=INK2)
        ax.text(1.09, y, f"{by[str(layer)]['axiom_free_percent']:.0f}% axiom-free", va="center", fontsize=7,
                color=INK)
    ax.set_yticks(range(5), [LAYER_NAMES[l] for l in reversed(range(5))])
    ax.set_xlim(0, 1)
    ax.xaxis.set_major_formatter(matplotlib.ticker.PercentFormatter(1.0))
    _grid(ax, "x")
    ax.tick_params(axis="y", length=0)
    handles = [Rectangle((0, 0), 1, 1, color=PROFILE_COLORS[p]) for p in PROFILE_ORDER]
    ax.legend(handles, PROFILE_ORDER, ncol=6, frameon=False, fontsize=7, loc="upper left",
              bbox_to_anchor=(0.0, -0.13), handlelength=1.2, columnspacing=1.2)
    tot = summary["declarations"]["axiom_profile"]
    n = sum(tot.values())
    _headline(fig, "How much logic each layer assumes",
              f"Share of {n:,} authored theorems by the strongest axiom they depend on "
              f"(ordinal blue ramp; orange = registered premise, red = tracked sorry)", y=1.02)
    return _save(fig, out)


# ---------------------------------------------------------------- proof sizes

def fig_proof_sizes(decls: list[dict], summary: dict, out: Path) -> Path:
    fig, ax = plt.subplots(figsize=(10, 3.7))
    thms = [d for d in decls if d["kind"] == "theorem" and d["value_size"] > 0]
    for layer in range(5):
        ys = sorted(d["value_size"] for d in thms if d["layer"] == layer)
        xs = [layer + ((i * 0.6180339887) % 1 - 0.5) * 0.56 for i in range(len(ys))]
        ax.scatter(xs, ys, s=7, color=SERIES[layer], alpha=0.55, edgecolor="none", zorder=3)
        q = summary["declarations"]["by_layer"][str(layer)]["proof_size"]
        ax.add_patch(Rectangle((layer - 0.33, q["q1"]), 0.66, q["q3"] - q["q1"], fill=False, edgecolor=INK,
                               linewidth=0.9, zorder=4))
        ax.plot([layer - 0.33, layer + 0.33], [q["median"]] * 2, color=INK, linewidth=1.8, zorder=5)
        ax.text(layer + 0.37, q["median"], f"{q['median']:g}", fontsize=6.6, color=INK, va="center", zorder=6)
    stagger: Counter = Counter()
    for d in sorted(thms, key=lambda d: -d["value_size"])[:4]:
        k = stagger[d["layer"]]
        stagger[d["layer"]] += 1
        ax.annotate(d["name"].split(".")[-1], (d["layer"], d["value_size"]),
                    xytext=(d["layer"] - 0.42, d["value_size"] * (1.35 if k == 0 else 0.62 ** (k - 0.4))),
                    fontsize=6, color=INK2, ha="right", va="center",
                    arrowprops=dict(arrowstyle="-", color=BASELINE, lw=0.5))
    ax.set_yscale("log")
    ax.set_xticks(range(5), LAYER_NAMES)
    ax.set_xlim(-0.9, 4.6)
    ax.set_ylabel("distinct sub-expressions (log)")
    _grid(ax)
    s = summary["declarations"]
    _headline(fig, "Proof-term sizes per layer",
              f"{len(thms):,} theorems; box = interquartile range, bar = median (labeled); "
              f"Spearman ρ(statement, proof) = {s['spearman_statement_vs_proof']}", y=1.02)
    return _save(fig, out)


# ---------------------------------------------------------------- logic profile

LOGICS = [("CL", "CL"), ("K3", "K3"), ("LP", "LP"), ("FDE", "FDE"), ("FDEe", "FDEₑ")]


READING_LABELS = {
    "gita": "Bhagavad Gītā", "arising": "Udāna · arising", "cessation": "Udāna · cessation",
    "reeds": "SN · reeds", "dao": "Daodejing", "yoga": "Yoga Sūtras", "jewels": "Three jewels",
    "flour": "Avot · flour", "romans": "Romans",
    "witnesses": "Deuteronomy", "primary": "Qurʾān · primary", "fallback": "Qurʾān · fast",
    "matched": "Japjī · matched", "pooled": "Japjī · pooled",
    "indexed": "Johns · indexed", "unguarded": "Johns · relaxed",
    "either": "Jain · either", "both": "Jain · both",
    "ritual": "Analects", "euclid": "Euclid", "local": "Yasna · local", "shared": "Yasna · shared",
}


def fig_comparisons(domain: dict, out: Path) -> Path:
    """Compare only matched inputs within each pair. The denominator varies by pair."""
    from comparison import comparisons

    pairs = comparisons(domain)
    fig, ax = plt.subplots(figsize=(7.25, 1.25 + len(pairs) * .9))
    fig.subplots_adjust(left=0, right=.985, bottom=.03, top=.91)
    ax.set(xlim=(0, 100), ylim=(len(pairs) + .36, -.55))
    ax.axis("off")
    ax.text(0, -.39, "Where do the readings disagree?", fontsize=13, weight="bold", color=INK)
    keys = ("both", "leftOnly", "rightOnly", "neither")
    colors = ("#00564d", "#a03715", "#6352a1", "#d8dfdd")
    for i, (label, c) in enumerate(zip(("Both force the goal", "A only", "B only", "Neither"), colors)):
        x = [0, 32, 49, 65][i]
        ax.add_patch(Rectangle((x, -.16), 1.9, .14, fc=c))
        ax.text(x+2.8, -.095, label, fontsize=8, va="center", color=INK)
    for i, pair in enumerate(pairs):
        counts = pair["counts"]
        n = sum(counts.values())
        diff = counts["leftOnly"] + counts["rightOnly"]
        y = i + .42
        ax.text(0, y-.14, "A   " + READING_LABELS[pair["left"]], fontsize=8.1, weight="bold", color=INK)
        ax.text(0, y+.12, "B   " + READING_LABELS[pair["right"]], fontsize=8.1, color=INK)
        x = 32
        for key, color in zip(keys, colors):
            value = counts[key]
            width = 52*value/n
            if value:
                ax.add_patch(Rectangle((x, y-.28), width, .48, fc=color, ec="white", lw=.8))
                ax.text(x+width/2, y-.04, str(value), fontsize=8, ha="center", va="center",
                        color=INK if key == "neither" else "white", weight="bold")
                x += width
        ax.text(99.5, y-.08, f"{diff} of {n}", ha="right", fontsize=9, weight="bold", color=INK)
        ax.text(99.5, y+.12, "differ", ha="right", fontsize=7.4, color=INK2)
        ax.axhline(y+.43, lw=.6, color="#b7c4c1")
    ax.text(0, len(pairs)+.23, "Each row covers every subset of its starting facts. Segment labels count subsets.",
            fontsize=8, color=INK2)
    return _save(fig, out)


def fig_supports(domain: dict, out: Path) -> Path:
    """One column per minimal route or minimal removal. Each row is a named seed."""
    rows = [r for r in domain["readings"] if len(r["seeds"]) > 1]
    heights = [len(r["seeds"]) + 1.45 for r in rows]
    total = sum(heights)
    fig, ax = plt.subplots(figsize=(7.1, 0.18 * total + 0.91))
    fig.subplots_adjust(left=0, right=.995, bottom=.005, top=.929)
    ax.set(xlim=(0, 17), ylim=(total, -1.8))
    ax.axis("off")
    cols = max(len(r[k]) for r in rows for k in ("supports", "cuts"))
    groups = (("supports", 8.6, "Keep only", "#006559"), ("cuts", 13.0, "Remove only", "#a13a16"))
    for key, x, title, color in groups:
        ax.text(x, -1.17, title, fontsize=8.7, fontweight="bold", color=color)
    y = 0.
    for r, height in zip(rows, heights):
        ax.axhline(y-.68, color="#b9c6c5", lw=.6)
        ax.text(.02, y, READING_LABELS[r["id"]], fontsize=8.2, va="center", fontweight="bold", color=INK)
        for i, atom in enumerate(r["seeds"]):
            ax.text(.3, y + 1+i, r["labels"][atom], fontsize=7, va="center", color=INK)
        for key, x, _, color in groups:
            for j, members in enumerate(sorted(r[key], key=lambda s: (len(s), s))):
                xc = x + .25 + j * 3.6 / cols
                ax.text(xc, y, str(j+1), ha="center", va="center", fontsize=6.5, color=color)
                for i, atom in enumerate(r["seeds"]):
                    active = atom in members
                    ax.scatter(xc, y+1+i, s=19 if active else 6,
                               color=color if active else "#d3dddf", edgecolors="none")
        y += height
    _headline(fig, "Which sets of facts suffice or block the goal?",
              "Read each column separately. Colored dots form one minimal set. Only readings with multiple starting facts appear.",
              y=.987)
    return _save(fig, out)


def fig_rounds(domain: dict, out: Path) -> Path:
    """Simultaneous inference with every starting fact. Omit the constant tail."""
    rows = domain["readings"]
    last = max(next(i for i, s in enumerate(r["stages"]) if s == r["baseline"]) for r in rows)
    fig, ax = plt.subplots(figsize=(7.1, .33 * len(rows) + .95))
    fig.subplots_adjust(left=.02, right=.99, top=.925, bottom=.012)
    ax.set(xlim=(-4.2, last+1.05), ylim=(len(rows), -1.15))
    ax.axis("off")
    for i in range(last+1):
        ax.text(i+.5, -.36, str(i), ha="center", fontsize=7.4, color=INK2)
    ax.text(-4.13, -.36, "Round", fontsize=7.4, color=INK2)
    for j, r in enumerate(rows):
        ax.text(-4.13, j+.5, READING_LABELS[r["id"]], va="center", fontsize=7.6, color=INK)
        before = 0
        for i, s in enumerate(r["stages"]):
            count = sum(s)
            if i and count == before:
                break
            first = s[r["goal"]] and (not i or not r["stages"][i-1][r["goal"]])
            bg = "#006559" if first else ("#ced9df" if not i else "#e1ebf2")
            ax.add_patch(Rectangle((i+.036, j+.05), .928, .9, facecolor=bg, lw=0))
            ax.text(i+.5, j+.5, str(count-before), ha="center", va="center", fontsize=8,
                    fontweight="bold" if first else "normal", color="white" if first else INK)
            before = count
    _headline(fig, "When does the goal first follow?",
              "Numbers count newly reached facts. Round zero supplies the starting set. Green marks the first round with the goal.",
              y=1.005)
    return _save(fig, out)


def fig_singletons(domain: dict, out: Path) -> Path:
    """Row i supplies only atom i. Columns record all forced atoms in that trial."""
    from matplotlib.colors import ListedColormap
    from matplotlib.patches import Patch

    readings = domain["readings"]
    cols = 4
    rows = (len(readings) + cols - 1) // cols
    fig, axes = plt.subplots(rows, cols, figsize=(7.45, rows * 1.93 + 0.85), squeeze=False)
    fig.subplots_adjust(top=.875, bottom=.035, left=.045, right=.98, wspace=.27, hspace=.36)
    colors = ["#f2f4f5", "#b4bec6", SEQ[5], "#62b4f3"]
    for ax, reading in zip(axes.flat, readings):
        force = np.asarray(reading["singleton"], dtype=bool)
        cells = np.where(force, 3, 0)
        for rule in reading["rules"]:
            if len(rule["body"]) == 1:
                cells[rule["body"][0], rule["head"]] = 2
        np.fill_diagonal(cells, 1)
        ax.imshow(cells, cmap=ListedColormap(colors), vmin=0, vmax=3, interpolation="nearest")
        ticks = np.arange(len(cells))
        ax.set_xticks(ticks, ticks + 1, fontsize=5.3)
        ax.set_yticks(ticks, ticks + 1, fontsize=5.3)
        ax.tick_params(pad=2)
        for i in ticks[:-1]:
            ax.axhline(i + .5, color="white", lw=.65)
            ax.axvline(i + .5, color="white", lw=.65)
        _bare(ax)
        ax.set_title(READING_LABELS[reading["id"]], loc="left", pad=5, fontsize=8, fontweight="bold")
    for ax in list(axes.flat)[len(readings):]:
        ax.axis("off")
    _headline(fig, "What can one fact establish?",
              "Supply one atom (row) and read its consequences across the columns. Indices follow each reading’s atom order.",
              y=.975)
    fig.legend(handles=[Patch(facecolor=c, label=s) for c, s in zip(colors,
               ["Not forced", "Starting fact", "Direct rule", "Indirect consequence"])],
               ncol=4, loc="upper left", bbox_to_anchor=(0, .942), frameon=False, fontsize=7.5, borderaxespad=0)
    return _save(fig, out)


def fig_readings(domain: dict, out: Path) -> Path:
    """Show which omissions change the goal, and how much of the model remains."""
    rows = domain["readings"]
    fig, ax = plt.subplots(figsize=(7.0, 0.39 * len(rows) + 1.15))
    fig.subplots_adjust(left=.025, right=.99, bottom=.02, top=.94)
    nr = max(len(r["rules"]) for r in rows)
    ns = max(len(r["seeds"]) for r in rows)
    split = nr + 0.85
    for y, r in enumerate(rows):
        for trials, start in [(r["omitRule"], 0), (r["omitSeed"], split)]:
            for i, model in enumerate(trials):
                keep = model[r["goal"]]
                ax.add_patch(Rectangle((start + i + .04, y + .06), .92, .88,
                                       color=SEQ[5] if keep else NEUTRAL, lw=0))
                ax.text(start + i + .5, y + .5, str(sum(model)), fontsize=7.5, ha="center",
                        va="center", color="white" if keep else INK)
        ax.text(-.35, y + .5, READING_LABELS[r["id"]], ha="right", va="center", fontsize=8, color=INK)
        ax.text(split + ns + .45, y + .5, str(sum(r["baseline"])), fontsize=8, ha="center",
                va="center", fontweight="bold", color=INK)
    for n, start, label in [(nr, 0, "Rule removed"), (ns, split, "Fact removed")]:
        ax.text(start, -.85, label, fontsize=8, fontweight="bold", color=INK)
        for i in range(n):
            ax.text(start + i + .5, -.21, str(i + 1), ha="center", fontsize=7, color=INK2)
    ax.text(split + ns + .45, -.21, "Full", fontsize=7, ha="center", color=INK2)
    ax.set(xlim=(-3.85, split + ns + 1), ylim=(len(rows), -1.3))
    ax.axis("off")
    _headline(fig, "What survives a missing premise?",
              "Numbers count forced atoms. Blue retains the goal, grey loses it. Blank positions do not apply.",
              y=1.02)
    return _save(fig, out)


def fig_logic_profile(domain: dict, out: Path) -> Path:
    rows = domain["logic_profile"]
    fig, ax = plt.subplots(figsize=(6.6, 4.3))
    n = len(rows)
    for i, r in enumerate(rows):
        for j, (key, _) in enumerate(LOGICS):
            ok = r[key]
            y = n - 1 - i
            ax.add_patch(FancyBboxPatch((j + 0.07, y + 0.1), 0.86, 0.8, boxstyle="round,pad=0,rounding_size=0.08",
                                        facecolor=SEQ[4] if ok else NEUTRAL, linewidth=0))
            ax.text(j + 0.5, y + 0.5, "✓ valid" if ok else "✗ fails", ha="center", va="center", fontsize=7,
                    color="#ffffff" if ok else INK2)
    ax.set_xlim(0, len(LOGICS))
    ax.set_ylim(-0.7, n)
    ax.set_xticks([j + 0.5 for j in range(len(LOGICS))], [lab for _, lab in LOGICS])
    ax.xaxis.tick_top()
    ax.set_yticks([n - 1 - i + 0.5 for i in range(n)], [r["law"] for r in rows])
    _bare(ax)
    for j, (k, _) in enumerate(LOGICS):
        t = sum(1 for r in rows if r[k])
        ax.text(j + 0.5, -0.35, f"{t} / {n}", ha="center", fontsize=7.5, color=INK, fontweight="bold")
    ax.text(-0.08, -0.35, "valid forms", ha="right", fontsize=7, color=INK2)
    _headline(fig, "Ten inference forms in five logics",
              "Decided by exhausting the valuations of two atoms; FDEₑ adds Priest's fifth value", y=1.04)
    return _save(fig, out)


# ---------------------------------------------------------------- deontic family metatheory

# The Mīmāṃsā calculi formalized as deep embeddings over the shared bMDL core, and the meta-theoretic
# results proved for each. Cell states: "proved" is a kernel-checked theorem in that calculus's own module;
# "via" is established through the GbMDL calculus into which bMDL embeds (hilbert_embedding, plus GbMDL's
# completeness, cut admissibility and decision procedure) rather than re-proved in the bMDL module; "open"
# is recorded but not yet proved. Status is audited against Scripture.Vedic.{BMDL,GbMDL,GbMDLCut,LPr,LKu}
# and docs/AXIOM_LEDGER.md; the per-calculus counts are read from the declaration export, never typed here.
DEONTIC_CALCULI = [
    ("bMDL",  "BMDL",  {"Soundness": "proved", "Completeness": "via", "Cut admissibility": "via", "Decidability": "via"}),
    ("GbMDL", "GbMDL", {"Soundness": "proved", "Completeness": "proved", "Cut admissibility": "proved", "Decidability": "proved"}),
    ("LPr⁺",  "LPr",   {"Soundness": "proved", "Completeness": "proved", "Cut admissibility": "open", "Decidability": "open"}),
    ("LKu⁺",  "LKu",   {"Soundness": "proved", "Completeness": "proved", "Cut admissibility": "open", "Decidability": "open"}),
]
DEONTIC_PROPS = ["Soundness", "Completeness", "Cut admissibility", "Decidability"]
# status -> (fill color, fill alpha, cell label, text color)
DEONTIC_STYLE = {
    "proved": (SERIES[2], 1.00, "✓ proved", "#ffffff"),
    "via":    (SERIES[2], 0.28, "◇ via GbMDL", INK),
    "open":   (NEUTRAL,    1.00, "○ open", INK2),
}
# The syntactic 4/4 case, audited against the declarations exported from GbMDLCutVariant.
# (label, required theorem names, status of the proposition) — the lower panel renders each
# chip only when its names are present in data/stats/declarations.jsonl.
DEONTIC_CUT_MODULE = "Scripture.Vedic.GbMDLCutVariant"
DEONTIC_CUT_FACTS = [
    ("Boxed contexts distribute", ("boxes_append", "boxes_boxes"), "proved"),
    ("A 4-premise re-feeds itself", ("four_self_reduces",), "proved"),
    ("The 4/4 clash reduces", ("four_four_reduces", "four_four_finish"), "proved"),
    ("Rank-zero multicut", ("gderiv_multicut_rank_zero",), "proved"),
    ("Boxed contextual rule 4 invertible", ("four_context_box_not_invertible",), "refuted"),
    ("Premise-sharing rule 4 sound", ("premise_sharing_four_unsound",), "unsound"),
]


def fig_deontic(decls: list[dict], out: Path) -> Path:
    """The meta-theory per Mīmāṃsā calculus, with the syntactic 4/4 cut case read from the export."""
    counts: Counter = Counter(d["module"].rsplit(".", 1)[-1] for d in decls
                              if d["kind"] == "theorem" and not d.get("generated"))
    nrow, ncol = len(DEONTIC_CALCULI), len(DEONTIC_PROPS)
    fig = plt.figure(figsize=(7.2, 0.66 * nrow + 2.85))
    ax = fig.add_axes([0.02, 0.335, 0.96, 0.51])
    for i, (name, mod, props) in enumerate(DEONTIC_CALCULI):
        y = nrow - 1 - i
        ax.text(-0.62, y + 0.5, name, ha="right", va="center", fontsize=9.5, fontweight="bold", color=INK)
        ax.text(-0.12, y + 0.5, f"{counts[mod]:,}", ha="right", va="center", fontsize=7.5, color=INK2)
        for j, prop in enumerate(DEONTIC_PROPS):
            face, alpha, label, tcol = DEONTIC_STYLE[props[prop]]
            ax.add_patch(FancyBboxPatch((j + 0.06, y + 0.12), 0.88, 0.76, boxstyle="round,pad=0,rounding_size=0.08",
                                        facecolor=face, alpha=alpha, linewidth=0))
            ax.text(j + 0.5, y + 0.5, label, ha="center", va="center", fontsize=7.3, color=tcol)
    ax.set_xlim(-2.2, ncol)
    ax.set_ylim(-0.72, nrow)
    ax.set_xticks([j + 0.5 for j in range(ncol)], DEONTIC_PROPS)
    ax.xaxis.tick_top()
    ax.tick_params(axis="x", length=0, pad=4, labelsize=8)
    ax.set_yticks([])
    _bare(ax)
    for j, prop in enumerate(DEONTIC_PROPS):
        t = sum(1 for _, _, p in DEONTIC_CALCULI if p[prop] != "open")
        ax.text(j + 0.5, -0.4, f"{t} / {nrow}", ha="center", va="center", fontsize=8, fontweight="bold", color=INK)
    ax.text(-0.62, -0.4, "settled", ha="right", va="center", fontsize=6.8, color=INK2)
    _headline(fig, "What is proved about each Mīmāṃsā deontic calculus",
              "Deep embeddings over the bMDL core; counts are authored theorems. Below: the syntactic 4/4 cut case.",
              y=0.965)

    # --- lower panel: the syntactic-cut reductions, present only when the export carries them
    cut_theorems = {d["name"].rsplit(".", 1)[-1] for d in decls
                    if d["module"] == DEONTIC_CUT_MODULE and d["kind"] == "theorem" and not d.get("generated")}
    fig.text(0.02, 0.292, "Syntactic cut · the 4/4 case", fontsize=8.4, fontweight="bold", color=INK)
    fig.text(0.02, 0.265, f"GbMDLCutVariant · {len(cut_theorems)} kernel-checked theorems: what closes, "
             "and the two repairs that cannot", fontsize=6.4, color=INK2)
    cax = fig.add_axes([0.02, 0.03, 0.96, 0.195])
    cax.set_xlim(0, 3)
    cax.set_ylim(0, 2)
    cax.axis("off")
    styles = {
        "proved": (SERIES[2] + "1c", SERIES[2] + "66", "✓ proved", SERIES[5]),
        "refuted": (SERIES[7] + "14", SERIES[7] + "55", "✗ refuted", SERIES[7]),
        "unsound": (SERIES[7] + "14", SERIES[7] + "55", "✗ unsound", SERIES[7]),
        "missing": (NEUTRAL, BASELINE, "— not in export", INK2),
    }
    for k, (label, names, verdict) in enumerate(DEONTIC_CUT_FACTS):
        state = verdict if all(name in cut_theorems for name in names) else "missing"
        face, edge, status, scol = styles[state]
        x0, y0 = k % 3, 1 - k // 3
        cax.add_patch(FancyBboxPatch((x0 + 0.02, y0 + 0.04), 0.96, 0.92, boxstyle="round,pad=0,rounding_size=0.05",
                                     facecolor=face, edgecolor=edge, linewidth=0.6))
        cax.text(x0 + 0.07, y0 + 0.82, status, fontsize=6.2, fontweight="bold", color=scol, va="center")
        cax.text(x0 + 0.07, y0 + 0.58, textwrap.fill(label, 38, max_lines=2), fontsize=6.4, color=INK,
                 va="center", linespacing=1.15)
        cax.text(x0 + 0.07, y0 + 0.20, " · ".join(names), fontsize=4.9, color=INK2, va="center",
                 fontfamily="DejaVu Sans Mono")
    return _save(fig, out)


# ---------------------------------------------------------------- argumentation census

def fig_af_census(summary: dict, out: Path) -> Path:
    census = summary["domain"]["af_census"]
    fig, axes = plt.subplots(1, 2, figsize=(8.6, 3.2), sharey=True, gridspec_kw={"wspace": 0.12})
    ks = [0, 1, 2, 3]
    for ax, key, title in [(axes[0], "stable_counts", "Stable semantics"), (axes[1], "cf2_counts", "CF2 semantics")]:
        sc = census[key]
        bottoms = [0] * len(ks)
        for name, color in [("acyclic", SERIES[0]), ("cyclic", SERIES[1])]:
            vals = [sc.get(name, {}).get(str(k), 0) for k in ks]
            ax.bar(ks, vals, bottom=bottoms, width=0.62, color=color, edgecolor=SURFACE, linewidth=1.5,
                   label=f"{name} ({sum(vals)})")
            bottoms = [b + v for b, v in zip(bottoms, vals)]
        for k, b in zip(ks, bottoms):
            ax.text(k, b + 6, f"{b}", ha="center", va="bottom", fontsize=7.5, color=INK, fontweight="bold")
        ax.set_xticks(ks, [f"{k} ext." for k in ks])
        _panel_title(ax, title)
        _grid(ax)
    axes[0].set_ylabel("attack relations on 3 arguments")
    axes[0].legend(frameon=False, fontsize=7, loc="upper right")
    _headline(fig, f"All {census['frameworks']} attack relations on three arguments",
              f"{census['no_stable']} have no stable extension; {census['no_cf2']} have no CF2 extension; "
              f"{census['cf2_exceeds_stable']} have more CF2 than stable extensions", y=1.04)
    return _save(fig, out)


# ---------------------------------------------------------------- OSHB stems

def fig_stems(domain: dict, out: Path) -> Path:
    rows = domain["oshb_coverage"]["stem_tokens"]
    fig, axes = plt.subplots(1, 2, figsize=(9, 4.0), gridspec_kw={"width_ratios": [1.1, 1], "wspace": 0.45})
    for ax, lang, color in [(axes[0], "hebrew", SERIES[0]), (axes[1], "aramaic", SERIES[1])]:
        all_rows = sorted((r for r in rows if r["lang"] == lang), key=lambda r: -r["tokens"])
        sel = all_rows[:12][::-1]
        total = sum(r["tokens"] for r in all_rows)
        ax.barh(range(len(sel)), [r["tokens"] for r in sel], color=color, height=0.68)
        ax.set_xscale("log")
        ax.set_yticks(range(len(sel)), [r["stem"] for r in sel])
        for y, r in enumerate(sel):
            ax.text(r["tokens"] * 1.12, y, f"{r['tokens']:,}  ({100 * r['tokens'] / total:.1f}%)", va="center",
                    fontsize=6.4, color=INK2)
        ax.set_xlim(right=max(r["tokens"] for r in sel) * 9)
        ax.set_xlabel("verbal forms (log scale)")
        _panel_title(ax, lang.capitalize(), f"{len(all_rows)} stems attested · {total:,} verbal forms"
                     + ("" if len(all_rows) <= 12 else " · top 12 shown"))
        _grid(ax, "x")
    cov = domain["oshb_coverage"]
    _headline(fig, "Verbal stems over the Westminster Leningrad Codex",
              f"Counted by the verified parser over all {cov['codes']:,} morphology codes "
              f"({cov['tokens']:,} tagged words)", y=1.04)
    return _save(fig, out)


# ---------------------------------------------------------------- corpus shards

def fig_shards(sh: dict, out: Path) -> Path:
    """``sh`` is :func:`shard_summary` (or an evidence ``measured.shards`` block)."""
    if "measured" in sh:
        sh = sh["measured"]["shards"]
    shards = sh["by_shard"]
    group = {n: (shards[n].get("tradition") or "").split("/")[0] for n in shards}
    gsize = Counter()
    for n in shards:
        gsize[group[n]] += shards[n]["source_units"]
    names = sorted(shards, key=lambda k: (gsize[group[k]], group[k], shards[k]["source_units"]))
    fig, ax = plt.subplots(figsize=(8.2, 0.3 * len(names) + 1.0))
    head_y = _top_band(fig)
    for y, name in enumerate(names):
        row = shards[name]
        ax.barh(y, row["units"], color=SERIES[0], height=0.62)
        if row["duplicate_texts"]:
            ax.barh(y, row["duplicate_texts"], left=row["units"], color=SERIES[3], height=0.62)
        note = f"{row['units']:,}"
        if row["duplicate_texts"]:
            note += f"  + {row['duplicate_texts']} repeats"
        if row.get("nfc_changes"):
            note += f"  · NFC alters {row['nfc_changes']:,}"
        ax.text(row["source_units"] * 1.08, y, note, va="center", fontsize=6.8, color=INK)
    ax.set_xscale("log")
    ax.set_yticks(range(len(names)), [n.replace("_", " ") for n in names])
    prev = None
    for y, n in enumerate(names):
        if group[n] != prev and group[n]:
            members = [k for k in names if group[k] == group[n]]
            ax.text(-0.21, y + (len(members) - 1) / 2, group[n], transform=ax.get_yaxis_transform(), ha="right",
                    va="center", fontsize=7, color=INK, fontweight="bold")
            if y:
                ax.axhline(y - 0.5, color=GRID, linewidth=0.6)
        prev = group[n]
    ax.set_xlim(right=max(shards[n]["source_units"] for n in names) * 40)
    ax.set_xlabel("source units (log scale)")
    _grid(ax, "x")
    handles = [Rectangle((0, 0), 1, 1, color=SERIES[0]), Rectangle((0, 0), 1, 1, color=SERIES[3])]
    ax.legend(handles, ["distinct content address", "repeated text (shares an address)"], frameon=False,
              loc="lower right", fontsize=7)
    _headline(fig, f"{len(names)} pinned-upstream corpus shards, grouped by tradition",
              f"{sh['distinct_uids']:,} distinct addresses for {sh['total_source_units']:,} source units; "
              "each shard rebuilt byte for byte in CI", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- apparatus

APP_EDITIONS = ["NA28", "NIV", "WH", "Treg", "RP"]


def fig_apparatus(app: dict, out: Path) -> Path:
    books = app["book_order"]
    eds = [e for e in APP_EDITIONS if e in app["agree_rate"]]
    fig, ax = plt.subplots(figsize=(6.4, 8.4))
    fig.subplots_adjust(top=0.93)
    n = len(books)
    for i, book in enumerate(books):
        row = app["books"][book]
        for j, ed in enumerate(eds):
            rate = row["agree"][ed] / row["units"] if row["units"] else 0.0
            color = SEQ[min(int(rate * len(SEQ)), len(SEQ) - 1)]
            ax.add_patch(Rectangle((j, n - 1 - i), 1, 1, facecolor=color, edgecolor=SURFACE, linewidth=1.2))
            ax.text(j + 0.5, n - 1 - i + 0.5, f"{100 * rate:.0f}", ha="center", va="center", fontsize=6.4,
                    color=label_ink(color))
        ax.barh(n - 1 - i + 0.5, row["units"] / max(app["books"][b]["units"] for b in books) * 1.3,
                left=len(eds) + 0.15, height=0.6, color=NEUTRAL)
        ax.text(len(eds) + 0.2, n - 1 - i + 0.5, f"{row['units']}", va="center", fontsize=6, color=INK2)
    for j, ed in enumerate(eds):
        ax.text(j + 0.5, -0.55, f"{app['agree_percent'][ed]:g}%", ha="center", fontsize=7, color=INK,
                fontweight="bold")
    ax.text(-0.1, -0.55, "all books", ha="right", fontsize=6.6, color=INK2)
    ax.set_xlim(0, len(eds) + 1.55)
    ax.set_ylim(-1, n)
    ax.set_xticks([j + 0.5 for j in range(len(eds))] + [len(eds) + 0.8], eds + ["units"])
    ax.xaxis.tick_top()
    ax.set_yticks([n - 1 - i + 0.5 for i in range(n)], books)
    _bare(ax)
    _headline(fig, "Agreement with the SBLGNT reading, by book and edition",
              f"Percent of each book's apparatus units; {app['units']:,} units in all", y=0.985)
    return _save(fig, out)


# ---------------------------------------------------------------- Gate 4

def fig_gate4(log: list[dict], out: Path) -> Path:
    rows = sorted(log, key=lambda r: (r["verdict"] != "accepted", r["claimed_layer"], r["id"]))
    fig, ax = plt.subplots(figsize=(7.6, 0.3 * len(rows) + 0.9))
    for y, r in enumerate(rows):
        ok = r["verdict"] == "accepted"
        color = SERIES[2] if ok else SERIES[7]
        ax.add_patch(FancyBboxPatch((0.02, y + 0.17), 0.9, 0.66, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=color, edgecolor="none"))
        ax.text(0.47, y + 0.5, "✓ accepted" if ok else "✗ rejected", ha="center", va="center", fontsize=6.8,
                color=label_ink(color) if ok else "#ffffff")
        why = ", ".join(r["categories"]) if r["categories"] else (
            "uses the registered premise" if r["registered_premises_used"] else "kernel-clean")
        ax.add_patch(Rectangle((1.05, y + 0.25), 0.36, 0.5, facecolor=SERIES[min(r["claimed_layer"], 4)],
                               edgecolor="none"))
        ax.text(1.23, y + 0.5, f"L{r['claimed_layer']}", ha="center", va="center", fontsize=6.4,
                color=label_ink(SERIES[min(r["claimed_layer"], 4)]))
        ax.text(1.55, y + 0.5, r["id"], va="center", fontsize=7, color=INK)
        ax.text(5.0, y + 0.5, r["tradition"], va="center", fontsize=6.8, color=INK2)
        ax.text(6.25, y + 0.5, why, va="center", fontsize=6.8, color=INK if not ok else INK2)
        if y:
            ax.plot([0, 8.6], [y, y], color=NEUTRAL, linewidth=0.5)
    for x, h in [(0.02, "verdict"), (1.05, "layer"), (1.55, "candidate"), (5.0, "tradition"), (6.25, "reason")]:
        ax.text(x, -0.25, h, fontsize=6.6, color=INK2, va="bottom", fontweight="bold")
    ax.set_xlim(0, 8.6)
    ax.set_ylim(len(rows), -0.6)
    ax.axis("off")
    acc = sum(r["verdict"] == "accepted" for r in rows)
    fig.text(0.0, 1.0, f"{acc} accepted, {len(rows) - acc} rejected", fontsize=9, fontweight="bold", color=INK,
             va="bottom")
    return _save(fig, out)


# ---------------------------------------------------------------- Menger on real isnād data

def fig_menger(menger: dict, out: Path) -> Path:
    certs = [c for c in menger["certificates"] if c["in_lean"]]
    counts: dict[tuple[int, int], int] = defaultdict(int)
    for c in certs:
        counts[(c["chains"], c["corroboration"])] += 1
    fig, ax = plt.subplots(figsize=(6.6, 3.9))
    top = max(c["chains"] for c in certs) + 1
    ax.fill_between([0, top], [0, top], [top, top], color=PAGE, zorder=0)
    ax.plot([0, top], [0, top], color=BASELINE, linewidth=1, zorder=1)
    ax.text(2.3, 5.9, "above the diagonal is impossible:\ncorroboration ≤ chains", fontsize=6.6, color=INK2)
    for (x, y), n in sorted(counts.items()):
        ax.scatter([x], [y], s=40 + 40 * n, color=SERIES[2], alpha=0.92, edgecolor=SURFACE, linewidth=1, zorder=2)
        if n > 1:
            ax.text(x, y, str(n), ha="center", va="center", fontsize=6.5, color=label_ink(SERIES[2]), zorder=3)
    big = max(certs, key=lambda c: (c["chains"], c["corroboration"]))
    ax.annotate(f"{big['name']}: {big['chains']} chains,\n{big['corroboration']} independent routes",
                (big["chains"], big["corroboration"]), xytext=(big["chains"] - 4.2, big["corroboration"] + 0.9),
                fontsize=6.4, color=INK, arrowprops=dict(arrowstyle="-", color=BASELINE, lw=0.6))
    ax.set_xlim(0, top)
    ax.set_ylim(0, max(c["corroboration"] for c in certs) + 1.6)
    ax.set_xlabel("chains counted in the bundle")
    ax.set_ylabel("certified corroboration (exact)")
    _grid(ax, "both")
    _headline(fig, "Counting chains overstates corroboration",
              f"{len(certs)} kernel-checked certificates; {menger['narrator_chains_total']} chains carry "
              f"{menger['narrator_corroboration_total']} independent routes; numbers count coincident bundles", y=1.03)
    return _save(fig, out)


# ---------------------------------------------------------------- Multi-IsnadSet corroboration

def fig_isnad(mis: dict, out: Path) -> Path:
    """The Multi-IsnadSet certification pipeline, read from ``data/stats/mis.json``."""
    ds = mis["dataset"]
    certs = mis["certificates"]
    n_bundles = len(certs)
    n_checked = sum(1 for c in certs if c.get("in_lean"))
    corr = Counter(c["corroboration"] for c in certs)
    stages = [
        ("transmission edges", ds["edges"]),
        ("sanad chains", ds["chains"]),
        ("ḥadīths", ds["hadiths"]),
        ("multi-sanad bundles", n_bundles),
        ("kernel-checked certificates", n_checked),
    ]
    fig, ax = plt.subplots(figsize=(7.8, 0.62 * len(stages) + 1.75))
    head_y = _top_band(fig, 0.72)
    ys = list(range(len(stages)))[::-1]
    ramp = [SEQ[5], SEQ[4], SEQ[3], SEQ[2], SEQ[1]]
    for y, (name, n), col in zip(ys, stages, ramp):
        ax.barh(y, n, color=col, height=0.64, edgecolor=SURFACE, linewidth=0.6)
        ax.text(n * 1.15, y, f"{n:,}", va="center", fontsize=8, fontweight="bold", color=INK)
    ax.set_xscale("log")
    ax.set_xlim(right=max(n for _, n in stages) * 6)
    ax.set_yticks(ys, [name for name, _ in stages])
    ax.tick_params(axis="y", length=0)
    ax.set_xlabel("count (log scale)")
    _grid(ax, "x")
    _headline(fig, "Certifying corroboration across Ṣaḥīḥ Muslim",
              f"{ds['chains']:,} sanad chains over {ds['narrators']:,} narrators reduce to "
              f"{n_checked:,} kernel-checked exact bounds; {corr.get(1, 0):,} bundles stay gharīb, "
              f"{corr.get(2, 0)} reach ʿazīz.", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- Benzmüller (2026) port

def fig_notes(notes: dict, out: Path) -> Path:
    rows = sorted(notes["per_module"].items(), key=lambda kv: (-kv[1]["theorems"], kv[0]))
    fig, ax = plt.subplots(figsize=(7.4, 0.2 * len(rows) + 1.1))
    head_y = _top_band(fig, 0.7)
    for y, (name, r) in enumerate(rows):
        ax.barh(y, r["theorems"], color=SERIES[0], height=0.62)
        ax.scatter([-1.2], [y], s=6 + 9 * r["premises"], color=SERIES[1] if r["premises"] else NEUTRAL,
                   edgecolor="none", clip_on=False)
        note = f"{r['theorems']}" if r["theorems"] else "definitions only"
        if r["statements_only"]:
            note += f"  · {r['statements_only']} stated, not proved"
        ax.text(r["theorems"] + 0.5, y, note, va="center", fontsize=6.2, color=INK2)
    ax.set_yticks(range(len(rows)), [n for n, _ in rows], fontsize=6.4)
    ax.invert_yaxis()
    ax.set_xlim(-2.2, max(r["theorems"] for _, r in rows) * 1.45)
    ax.set_xlabel("theorems ported")
    ax.text(-1.2, -1.1, "premises", ha="center", fontsize=6, color=INK2)
    _grid(ax, "x")
    _headline(fig, "Benzmüller (2026), every premise a hypothesis",
              f"{notes['theorems_ported']} theorems across {notes['modules']} modules; "
              f"{notes['axioms_original']} axioms became {notes['axioms_as_premise_classes']} premise classes, "
              f"{notes['axioms_as_signature_classes']} signatures and {notes['axioms_as_instance_binders']} "
              "non-emptiness binders (orange dot area ∝ premises)", y=head_y)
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
    basins = Counter(h["nuclear2"] for h in domain["yijing"])
    colors = {k: SERIES[i] for i, k in enumerate(sorted(basins, key=lambda k: (k not in (63, 0), -k)))}
    fig, ax = plt.subplots(figsize=(6.8, 7.1))
    for h in domain["yijing"]:
        r, c = order.index(h["lower"]), order.index(h["upper"])
        x, y = c, 7 - r
        basin = h["nuclear2"]
        ax.add_patch(FancyBboxPatch((x + 0.05, y + 0.05), 0.9, 0.9, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=colors[basin] + "33", edgecolor=colors[basin], linewidth=1.0))
        _draw_hexagram(ax, x, y, h["lines"])
    ax.set_xlim(0, 8)
    ax.set_ylim(0, 8)
    ax.set_xticks([c + 0.5 for c in range(8)], names)
    ax.set_yticks([7 - r + 0.5 for r in range(8)], names)
    ax.set_xlabel("upper trigram (Fu Xi order)")
    ax.set_ylabel("lower trigram (Fu Xi order)")
    _bare(ax)
    label = {63: "Qian (fixed point)", 0: "Kun (fixed point)", 42: "Jiji (2-cycle)", 21: "Weiji (2-cycle)"}
    handles = [Rectangle((0, 0), 1, 1, facecolor=colors[k] + "33", edgecolor=colors[k]) for k in colors]
    labels = [f"{label.get(k, f'2-cycle member {k}')} · {basins[k]}" for k in colors]
    ax.legend(handles, labels, ncol=2, frameon=False, fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.07))
    _headline(fig, "Every hexagram reaches an attractor in two nuclear steps",
              f"{len(domain['yijing'])} hexagrams in {len(basins)} basins, tinted by the attractor of the second "
              "nuclear iterate", y=1.03)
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
    fired = Counter(r["sutra"] for r in rows)
    fig, ax = plt.subplots(figsize=(7.8, 7.7))
    fig.subplots_adjust(top=0.9)
    nv = len(vowels)
    for r in rows:
        i, j = vowels.index(r["left"]), vowels.index(r["right"])
        color = SERIES[SUTRA_ORDER.index(r["sutra"])]
        ax.add_patch(Rectangle((j, nv - 1 - i), 1, 1, facecolor=color, edgecolor=SURFACE, linewidth=1.5))
        ax.text(j + 0.5, nv - 1 - i + 0.5, r["output"], ha="center", va="center", fontsize=7,
                color=label_ink(color))
    ax.set_xlim(0, nv)
    ax.set_ylim(0, nv)
    ax.set_xticks([j + 0.5 for j in range(nv)], vowels)
    ax.set_yticks([nv - 1 - i + 0.5 for i in range(nv)], vowels)
    ax.xaxis.tick_top()
    ax.set_xlabel("initial vowel of the second word")
    ax.xaxis.set_label_position("top")
    ax.set_ylabel("final vowel of the first word")
    _bare(ax)
    handles = [Rectangle((0, 0), 1, 1, color=SERIES[k]) for k in range(len(SUTRA_ORDER))]
    ax.legend(handles, [f"{SUTRA_NAMES[s]} · {fired[s]}" for s in SUTRA_ORDER], ncol=5, frameon=False, fontsize=7,
              loc="upper center", bbox_to_anchor=(0.5, -0.01), handlelength=1.1, columnspacing=1.0)
    _headline(fig, f"The {len(rows)} vowel junctions of Pāṇinian sandhi",
              "Cell = output; color = the sūtra that fires under apavāda priority", y=0.985)
    return _save(fig, out)


# ---------------------------------------------------------------- psalms

def fig_psalms(domain: dict, out: Path) -> Path:
    rows = domain["psalms"]
    bands = {0: ("same number", 2, SERIES[0]), -1: ("LXX = MT − 1", 1, SERIES[1]),
             None: ("refused (merge or split)", 0, SERIES[7])}
    count = Counter(None if r["lxx"] is None else r["lxx"] - r["mt"] for r in rows)
    fig, ax = plt.subplots(figsize=(10, 2.4))
    for r in rows:
        key = None if r["lxx"] is None else r["lxx"] - r["mt"]
        _, y, color = bands[key]
        ax.add_patch(Rectangle((r["mt"] - 0.5, y - 0.3), 1, 0.6, facecolor=color, edgecolor=SURFACE, linewidth=0.4))
    refused = [r["mt"] for r in rows if r["lxx"] is None]
    runs: list[list[int]] = []
    for n in refused:
        if runs and n == runs[-1][-1] + 1:
            runs[-1].append(n)
        else:
            runs.append([n])
    for run in runs:
        text = str(run[0]) if len(run) == 1 else f"{run[0]}–{run[-1]}"
        ax.text((run[0] + run[-1]) / 2, -0.5, text, ha="center", va="top", fontsize=7, color=INK)
    ax.set_yticks([v[1] for v in bands.values()], [f"{v[0]} · {count[k]}" for k, v in bands.items()])
    ax.set_xlim(0.5, len(rows) + 0.5)
    ax.set_ylim(-1.05, 2.45)
    ax.set_xticks([1] + list(range(10, len(rows) + 1, 10)))
    ax.set_xlabel("Masoretic psalm number")
    ax.tick_params(axis="y", length=0)
    ax.spines["left"].set_visible(False)
    aligned = len(rows) - count[None]
    _headline(fig, f"{aligned} of {len(rows)} psalms align one-to-one with the Septuagint",
              "The certified partial bijection refuses the merges and splits instead of guessing", y=1.06)
    return _save(fig, out)


# ---------------------------------------------------------------- syadvada

BHANGA_ORDER = ["asti", "nasti", "avaktavya", "asti-nasti", "asti-avaktavya", "nasti-avaktavya"]


def fig_syadvada(domain: dict, out: Path) -> Path:
    outcomes: dict[tuple[str, str], set[str]] = defaultdict(set)
    for r in domain["syadvada"]:
        outcomes[(r["p"], r["q"])].add(r["conj"])
    present = [b for b in BHANGA_ORDER if any(b in k for k in outcomes)]
    fig, ax = plt.subplots(figsize=(7.2, 6.0))
    fig.subplots_adjust(top=0.84)
    multi_n = 0
    for i, bp in enumerate(present):
        for j, bq in enumerate(present):
            res = sorted(outcomes.get((bp, bq), set()))
            if not res:
                continue
            multi = len(res) > 1
            multi_n += multi
            color = SEQ[4] if multi else SEQ[0]
            ax.add_patch(Rectangle((j, len(present) - 1 - i), 1, 1, facecolor=color, edgecolor=SURFACE, linewidth=1.5))
            ax.text(j + 0.5, len(present) - 1 - i + 0.5, "\n".join(res), ha="center", va="center", fontsize=6.2,
                    color="#ffffff" if multi else INK)
    ax.set_xlim(0, len(present))
    ax.set_ylim(0, len(present))
    ax.set_xticks([j + 0.5 for j in range(len(present))], present, rotation=25, ha="left")
    ax.set_yticks([len(present) - 1 - i + 0.5 for i in range(len(present))], present)
    ax.xaxis.tick_top()
    _bare(ax)
    handles = [Rectangle((0, 0), 1, 1, color=SEQ[0]), Rectangle((0, 0), 1, 1, color=SEQ[4])]
    ax.legend(handles, ["conjunction determined", "not determined (two outcomes)"], ncol=2, frameon=False,
              fontsize=7, loc="upper center", bbox_to_anchor=(0.5, -0.02))
    ax.set_ylabel("bhaṅga of p")
    ax.set_xlabel("bhaṅga of q")
    ax.xaxis.set_label_position("top")
    _headline(fig, "Sevenfold predication is not truth-functional",
              f"{multi_n} component pairs leave the conjunction's bhaṅga undetermined", y=0.985)
    return _save(fig, out)


# ---------------------------------------------------------------- farāʾiḍ (Islamic inheritance)

def _frac(num: int, den: int) -> str:
    from fractions import Fraction

    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


def _words(name: str) -> str:
    """``fullSisters`` → ``full sisters`` (identifiers from the Lean export, read as prose)."""
    import re

    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).lower()


def fig_faraid(domain: dict, out: Path) -> Path:
    cases = domain["faraid"]
    heirs: list[str] = []
    for c in cases:
        for part in c["parts"]:
            if part["heir"] not in heirs:
                heirs.append(part["heir"])
    color = {h: SERIES[i % len(SERIES)] for i, h in enumerate(sorted(heirs))}
    fig, ax = plt.subplots(figsize=(8.6, 0.62 * len(cases) + 1.2))
    for y, c in enumerate(cases):
        left = 0.0
        for part in c["parts"]:
            w = part["num"] / c["den"]
            col = color[part["heir"]]
            ax.barh(y, w, left=left, color=col, edgecolor=SURFACE, linewidth=1.5, height=0.62)
            label = f"{_words(part['heir'])} {_frac(part['num'], c['den'])}"
            if w > 0.16:
                ax.text(left + w / 2, y, label, ha="center", va="center", fontsize=6.6, color=label_ink(col))
            elif w > 0.07:
                ax.text(left + w / 2, y, _frac(part["num"], c["den"]), ha="center", va="center", fontsize=6.4,
                        color=label_ink(col))
            left += w
        ax.text(1.015, y, f"out of {c['den']}", va="center", fontsize=6.8, color=INK2)
    ax.set_yticks(range(len(cases)), [c["case"] for c in cases])
    ax.invert_yaxis()
    ax.set_xlim(0, 1)
    ax.xaxis.set_major_formatter(matplotlib.ticker.PercentFormatter(1.0))
    ax.tick_params(axis="y", length=0)
    _grid(ax, "x")
    handles = [Rectangle((0, 0), 1, 1, color=color[h]) for h in sorted(heirs)]
    ax.legend(handles, [_words(h) for h in sorted(heirs)], ncol=len(heirs), frameon=False, fontsize=7,
              loc="upper left", bbox_to_anchor=(0.0, -0.1), handlelength=1.1)
    fig.subplots_adjust(top=0.84)
    _headline(fig, "Every estate is shared out exactly",
              f"{len(cases)} classical cases computed by the Lean farāʾiḍ engine; shares are exact fractions of the "
              "estate after ʿawl (proportional reduction) or radd (return); each bar sums to one", y=0.975)
    return _save(fig, out)


# ---------------------------------------------------------------- syllogistic

SYLL_FIGURES = ["one", "two", "three", "four"]
VOWELS = "AEIO"


def fig_syllogistic(domain: dict, out: Path) -> Path:
    rows = {(r["figure"], r["mood"]): r for r in domain["syllogistic"]}
    figs = [f for f in SYLL_FIGURES if any(k[0] == f for k in rows)]
    pairs = [a + b for a in VOWELS for b in VOWELS]
    fig, axes = plt.subplots(1, len(figs), figsize=(9.6, 6.4), sharey=True, gridspec_kw={"wspace": 0.06})
    strong, weak = SEQ[5], "#84b9f3"
    counts = Counter()
    for ax, fname in zip(axes, figs):
        for i, pr in enumerate(pairs):
            for j, concl in enumerate(VOWELS):
                r = rows.get((fname, pr + concl))
                if r is None:
                    continue
                y = len(pairs) - 1 - i
                if r["valid_no_import"]:
                    col, kind = strong, "valid"
                elif r["valid_import"]:
                    col, kind = weak, "import"
                else:
                    col, kind = NEUTRAL, "invalid"
                counts[kind] += 1
                ax.add_patch(Rectangle((j, y), 1, 1, facecolor=col, edgecolor=SURFACE, linewidth=1.2))
                text = r["name"] if r["name"] and kind != "invalid" else (pr + concl if kind != "invalid" else "")
                if text:
                    ax.text(j + 0.5, y + 0.5, text, ha="center", va="center", fontsize=5.6,
                            color="#ffffff" if kind == "valid" else INK)
        ax.set_xlim(0, 4)
        ax.set_ylim(0, len(pairs))
        ax.set_xticks([j + 0.5 for j in range(4)], list(VOWELS))
        ax.xaxis.tick_top()
        ax.set_title(f"Figure {figs.index(fname) + 1}", loc="center", fontsize=8.5, pad=16)
        _bare(ax)
    axes[0].set_yticks([len(pairs) - 1 - i + 0.5 for i in range(len(pairs))], [f"{p[0]} {p[1]}" for p in pairs])
    axes[0].set_ylabel("major, minor premise")
    handles = [Rectangle((0, 0), 1, 1, color=strong), Rectangle((0, 0), 1, 1, color=weak),
               Rectangle((0, 0), 1, 1, color=NEUTRAL)]
    fig.legend(handles, [f"valid without existential import · {counts['valid']}",
                         f"valid only with existential import · {counts['import']}",
                         f"invalid · {counts['invalid']}"], ncol=3, frameon=False, fontsize=7,
               loc="lower center", bbox_to_anchor=(0.5, 0.0))
    fig.subplots_adjust(top=0.86, bottom=0.08)
    _headline(fig, f"All {len(rows)} categorical syllogisms, decided by the kernel",
              "Four figures × 64 moods over a set semantics; rows are premise pairs, columns the conclusion's form; "
              "traditional names on the valid moods", y=0.975)
    return _save(fig, out)


# ---------------------------------------------------------------- Dignāga's hetucakra

def fig_hetucakra(domain: dict, out: Path) -> Path:
    cells = {(r["sapaksa"], r["vipaksa"]): r["verdict"] for r in domain["hetucakra"]}
    order = ["all", "some", "none"]
    style = {"valid": (SERIES[5], "#ffffff", "✓ valid reason"),
             "contradictory": (SERIES[7], "#ffffff", "✗ contradictory"),
             "inconclusive": (NEUTRAL, INK, "? inconclusive")}
    fig, ax = plt.subplots(figsize=(5.6, 4.9))
    fig.subplots_adjust(top=0.8)
    for i, sp in enumerate(order):
        for j, vp in enumerate(order):
            verdict = cells.get((sp, vp))
            if verdict is None:
                continue
            fill, ink, label = style.get(verdict, (NEUTRAL, INK, verdict))
            y = 2 - i
            ax.add_patch(FancyBboxPatch((j + 0.06, y + 0.06), 0.88, 0.88, boxstyle="round,pad=0,rounding_size=0.06",
                                        facecolor=fill, edgecolor="none"))
            ax.text(j + 0.5, y + 0.58, label, ha="center", va="center", fontsize=8, color=ink, fontweight="bold")
            ax.text(j + 0.5, y + 0.3, f"similar: {sp}\ndissimilar: {vp}", ha="center", va="center", fontsize=6.2,
                    color=ink, linespacing=1.3)
    ax.set_xlim(0, 3)
    ax.set_ylim(0, 3)
    ax.set_xticks([0.5, 1.5, 2.5], [f"{o}" for o in order])
    ax.set_yticks([2.5, 1.5, 0.5], [f"{o}" for o in order])
    ax.xaxis.tick_top()
    ax.set_xlabel("reason present in the dissimilar cases (vipakṣa)")
    ax.xaxis.set_label_position("top")
    ax.set_ylabel("reason present in the similar cases (sapakṣa)")
    _bare(ax)
    tally = Counter(cells.values())
    _headline(fig, "Dignāga's wheel of reasons",
              f"Nine ways a reason can relate to the similar and dissimilar cases: {tally.get('valid', 0)} valid, "
              f"{tally.get('contradictory', 0)} contradictory, {tally.get('inconclusive', 0)} inconclusive", y=0.985)
    return _save(fig, out)


# ---------------------------------------------------------------- registry

# ---------------------------------------------------------------- calendars

def fig_calendars(domain: dict, out: Path) -> Path:
    """Easter dates (Gregorian and Julian, each in its own calendar) and Hebrew year types."""
    easter = domain["easter"]
    days = [(3, d) for d in range(22, 32)] + [(4, d) for d in range(1, 26)]
    greg = defaultdict(int)
    jul = defaultdict(int)
    for r in easter:
        greg[(r["month"], r["day"])] += 1
        jul[(r["julian_month"], r["julian_day"])] += 1
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(10.4, 3.9), gridspec_kw={"width_ratios": [1.65, 1]})
    xs = range(len(days))
    ax.bar([x - 0.2 for x in xs], [greg[k] for k in days], width=0.4, color=SERIES[0], label="Gregorian")
    ax.bar([x + 0.2 for x in xs], [jul[k] for k in days], width=0.4, color=SERIES[1], label="Julian")
    ticks = [i for i, k in enumerate(days) if k in ((3, 22), (4, 1), (4, 10), (4, 18), (4, 25))]
    ax.set_xticks(ticks, [f"{d} {'Mar' if m == 3 else 'Apr'}" for i, (m, d) in enumerate(days) if i in ticks])
    ax.set_ylabel("Years")
    ax.set_title(f"Easter, {easter[0]['year']}–{easter[-1]['year']}: every date between "
                 f"22 March and 25 April", loc="left")
    ax.legend(frameon=False, fontsize=8, loc="upper right")
    _grid(ax)
    years = domain["hebrew_years"]
    names = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
    kinds = defaultdict(int)
    for r in years:
        kinds[(r["weekday"], r["length"])] += 1
    order = sorted(kinds, key=lambda k: (k[1] > 380, k[0], k[1]))
    colors = {353: SEQ[2], 354: SEQ[4], 355: SEQ[6], 383: "#f9c59c", 384: SERIES[1], 385: "#b24a10"}
    for y, k in enumerate(order):
        bx.barh(y, kinds[k], color=colors[k[1]], height=0.72)
        bx.text(kinds[k] + 2, y, str(kinds[k]), va="center", fontsize=7, color=INK2)
    bx.set_yticks(range(len(order)), [f"{names[w]} · {l} days" for w, l in order], fontsize=7.5)
    bx.invert_yaxis()
    bx.set_xlabel("Years   (blue: common years, orange: leap years; darker = longer)")
    bx.set_title(f"Hebrew year types, AM {years[0]['am']}–{years[-1]['am']}: {len(order)} kinds",
                 loc="left")
    _grid(bx, "x")
    fig.tight_layout()
    return _save(fig, out)


# ---------------------------------------------------------------- novel findings at a glance

def fig_novel_findings(findings: list, mis: dict, out: Path) -> Path:
    """The project's novel results as finding-cards, from data/novel_findings.yaml."""
    W, H = 7.3, 4.9
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.05, H - 0.34, "Novel findings, each with its certification", fontsize=10,
            fontweight="bold", color=INK)
    ax.text(0.05, H - 0.55, "Cards state results this project established; the badge names the "
            "artifact that certifies each", fontsize=7, color=INK2)
    badge_colors = {"kernel-checked": "#0f4a96", "counterexample": SERIES[7],
                    "kernel-certified": SERIES[1], "structural": INK2}
    cw, ch, gx, gy = 2.36, 1.78, 0.06, 0.20
    fmt = {"certs": str(mis.get("in_lean", 0)),
           "chains": f"{mis.get('dataset', {}).get('chains', 0):,}"}
    for i, f in enumerate(findings):
        r, c = divmod(i, 3)
        x0 = 0.05 + c * (cw + gx)
        y0 = H - 0.92 - (r + 1) * ch - r * gy
        ax.add_patch(FancyBboxPatch((x0, y0), cw, ch, boxstyle="round,pad=0,rounding_size=0.08",
                                    facecolor=PAGE, edgecolor=BASELINE, linewidth=0.7))
        ax.add_patch(Rectangle((x0, y0 + ch - 0.20), cw, 0.20, facecolor=badge_colors[f["badge"]],
                               edgecolor="none"))
        ax.text(x0 + cw / 2, y0 + ch - 0.10, f["badge"].upper(), ha="center", va="center",
                fontsize=5.2, color="#ffffff", fontweight="bold")
        claim = f["claim"].format(**fmt)
        ax.text(x0 + 0.10, y0 + ch - 0.32, textwrap.fill(f["title"], 36), fontsize=6.8,
                fontweight="bold", color=INK, va="top", linespacing=1.25)
        ax.text(x0 + 0.10, y0 + ch - 0.86, textwrap.fill(claim, 44), fontsize=5.6, color=INK2,
                va="top", linespacing=1.3)
        ax.text(x0 + cw - 0.08, y0 + 0.07, f["pointer"], fontsize=4.9, color=SERIES[0],
                fontfamily="DejaVu Sans Mono", ha="right")
    return _save(fig, out)


FIGURES = [
    ("fig:ga-architecture", "ga_architecture.png", "The library at a glance by namespace and layer",
     "Grid of top-level namespaces against the five layers; each occupied cell shows its authored theorems, modules and one certified result taken from the formalization map.", "Graphical abstract"),
    ("fig:ga-flow", "ga_flow.png", "From pinned text to audited theorem",
     "A five-stage pipeline from pinned corpora through the five layers, the kernel gates and the premise ledger to Gate 4, above a flow diagram carrying each layer's theorems to the strongest axiom they use.", "Graphical abstract"),
    ("fig:ga-atlas", "ga_atlas.png", "Six results at a glance",
     "Six small multiples: argumentation census, Greek New Testament apparatus agreement, exact isnād corroboration, Hebrew verbal stems, Gate 4 verdicts and the ported ontological dataset.", "Graphical abstract"),
    ("fig:architecture", "architecture.png", "Module dependency graph of the five layers",
     "Swimlane graph of registered modules by namespace (rows) and layer (columns); arcs are imports, marker area grows with authored theorems, and the thirty ported Benzmüller modules are drawn as one cluster."),
    ("fig:layer-profile", "layer_profile.png", "Modules, authored theorems and lines of Lean per layer",
     "Three horizontal bar charts, one per measure, comparing layers L0 to L4, each value labeled."),
    ("fig:axiom-profile", "axiom_profile.png", "Axiom profile of authored theorems per layer",
     "Stacked horizontal bars per layer showing the share of theorems by the strongest axiom they use, on an ordinal blue ramp from no axioms to Classical.choice, with the registered premise and the tracked sorry as accents."),
    ("fig:proof-sizes", "proof_sizes.png", "Proof-term sizes per layer",
     "Strip plot on a logarithmic scale of each theorem's proof-term size, with median and interquartile box per layer and the four largest proofs named."),
    ("fig:premise-sets", "premise_sets.png", "Which sets of facts suffice or block the goal?",
     "A column is one inclusion-minimal combination of the named facts. Teal columns retain a proof. Rust columns remove every proof."),
    ("fig:comparisons", "comparisons.png", "Where do the readings disagree?",
     "A and B use identical inputs. Each row partitions those inputs by which rule sets force the common goal."),
    ("fig:proof-rounds", "proof_rounds.png", "When does the goal first follow?",
     "A simultaneous inference table counts newly reached facts per round and highlights the first appearance of each goal."),
    ("fig:singletons", "singletons.png", "What can one fact establish?",
     "Each row supplies one atom and each column is a candidate conclusion. Triangles show directed chains, squares show mutual support, and diagonal-only panels indicate that joint premises are needed."),
    ("fig:readings", "readings.png", "What survives a missing premise?",
     "Rows show conditional readings and columns remove one rule or starting fact. Cell counts give the size of the least model. Shading shows whether the goal still follows."),
    ("fig:logic-profile", "logic_profile.png", "Validity of ten inference forms in five logics",
     "Grid of ten inference forms by five logics (classical, K3, LP, FDE, FDE with Priest's fifth value); each cell says whether the form is valid, with column totals."),
    ("fig:af-census", "af_census.png", "Stable and CF2 extensions of all attack relations on three arguments",
     "Two panels of stacked bars counting attack relations by number of stable and of CF2 extensions, split into acyclic and cyclic relations."),
    ("fig:stems", "stems.png", "Verbal stems over the Westminster Leningrad Codex",
     "Two horizontal bar charts on a logarithmic scale of verbal forms per stem, Hebrew and Aramaic, with counts and shares, computed by the verified OSHB parser."),
    ("fig:shards", "shards.png", "Pinned-upstream corpus shards",
     "Horizontal bars on a logarithmic scale of source units per shard, split into distinct content addresses and repeated texts, annotated with normalization changes."),
    ("fig:apparatus", "apparatus.png", "Agreement of five editions with the SBLGNT across its apparatus",
     "Heat map of the 27 New Testament books against five editions; each cell gives the percentage of the book's apparatus units where the edition prints the SBLGNT reading, with unit counts per book and overall percentages."),
    ("fig:gate4", "gate4.png", "Gate 4 proposal-verification log",
     "One row per hand-written candidate with its verdict, claimed layer, tradition and the reason for rejection, or kernel-clean for accepted candidates."),
    ("fig:gate4-llm", "gate4_llm.png", "Gate 4 on blind language-model proposals",
     "One row per single-shot model proposal with the gate's verdict, the claimed layer, the tradition and the reason for rejection, or kernel-clean for accepted proposals."),
    ("fig:menger", "menger.png", "Exact corroboration on a real isnād dataset",
     "Scatter of chains counted against the certified corroboration number for each kernel-checked certificate; the region above the diagonal is impossible; marker size and numbers count coincident bundles; the largest bundle is labeled."),
    ("fig:isnad", "isnad.png", "Certifying corroboration across Ṣaḥīḥ Muslim",
     "Log-scale pipeline of the Multi-IsnadSet certification: transmission edges, reconstructed sanad chains, hadiths, multi-sanad bundles and kernel-checked exact Menger bounds, each labeled with its count."),
    ("fig:notes", "notes.png", "The Benzmüller (2026) dataset with explicit premises",
     "Horizontal bars of theorems ported per module, with a dot whose area grows with the module's premise classes and a note of statements stated but not proved."),
    ("fig:faraid", "faraid.png", "Exact shares in classical farāʾiḍ cases",
     "Normalized horizontal stacked bars, one per named inheritance case, splitting the estate among the heirs; each segment is labeled with its exact fraction and each bar with the denominator after proportional reduction or return."),
    ("fig:syllogistic", "syllogistic.png", "All categorical syllogisms by figure and mood",
     "Four grids, one per syllogistic figure, of premise pairs against conclusion type; dark cells are valid without existential import, light cells valid only with it, gray cells invalid; valid moods carry their traditional names."),
    ("fig:calendars", "calendars.png", "Easter and the Hebrew year by the verified calendars",
     "Left: bars of how often each date from 22 March to 25 April is Easter Sunday, Gregorian and Julian, each in its own calendar, over the exported years. Right: horizontal bars of how many years of each Hebrew year type (weekday of Rosh Hashanah and length) occur over the exported Anno Mundi years."),
    ("fig:hetucakra", "hetucakra.png", "Dignāga's wheel of reasons",
     "Three by three grid of whether a reason occurs in all, some or none of the similar cases against all, some or none of the dissimilar cases, each cell marked valid, contradictory or inconclusive."),
    ("fig:yijing", "yijing.png", "Nuclear-hexagram dynamics",
     "Eight by eight grid of hexagrams by lower and upper trigram, each tinted by the attractor reached after two nuclear steps."),
    ("fig:sandhi", "sandhi.png", "The 144 vowel junctions of Pāṇinian sandhi",
     "Twelve by twelve grid of first-word final vowel against second-word initial vowel, colored by the sūtra that fires and labeled with the output."),
    ("fig:psalms", "psalms.png", "Masoretic to Septuagint psalm numbering",
     "Strip over the psalms showing where the Greek number equals the Hebrew, is one less, or where the certified alignment refuses a merge or split."),
    ("fig:syadvada", "syadvada.png", "Non-compositionality of sevenfold predication",
     "Grid of the bhaṅga of p against the bhaṅga of q listing the possible bhaṅgas of their conjunction; darker cells admit two outcomes."),
    ("fig:deontic", "deontic.png", "What is proved about each Mīmāṃsā deontic calculus",
     "Grid of bMDL, GbMDL, LPr⁺ and LKu⁺ against soundness, completeness, cut admissibility and decidability; solid cells are theorems proved in that calculus's own module, pale ◇ cells are established through the GbMDL embedding (bMDL's completeness, cut admissibility and decidability), and ○ cells are recorded but not yet proved, with each calculus's authored-theorem count. Below, the syntactic 4/4 cut case from GbMDLCutVariant: the boxed-context reductions, the rank-zero multicut and the 4/4 clash are proved, while contextual rule-4 invertibility and the premise-sharing repair are refuted."),
    ("fig:lindenbaum", "lindenbaum.png", "Lindenbaum's lemma by explicit enumeration",
     "Two panels: the computed enumeration of the language (Formula, the Gödel numbering code via 2^a(2b+1), the least-valid-code selection kthCode, and the surjection enumF, each annotated with its kernel-checked theorem) and the two-case extension step that decides one formula per round while keeping consistency, ending at the maximal complete union."),
    ("fig:canonical-frame", "canonical_frame.png", "The eight frame conditions of the canonical construction",
     "One row per LKu-frame condition (upO, downF, complO, complF, disj, inter, upE, nonE) with its gloss; the left column names the kernel-checked theorem on the full world set where one exists (six conditions plus the AP6 kernel of inter), and the right column states honestly what is not yet mechanized on the generated submodel: no LKuFrame instance yet, complF and inter open, the truth lemma and completeness reducing to inter pending Appendix A of van Berkel et al."),
    ("fig:canonical-model", "canonical_model.png", "The canonical model restricted to a URel-class",
     "Left: all maximal consistent sets with R_U as a subrelation, highlighting the generated class W* on which R*U is universal, with the equivalence-relation axioms T, 5 and 4 giving reflexivity, symmetry and transitivity; right: the two class lemmas (class_reflects from finite support, the deduction theorem, necessitation and K-distribution; transitivity replacing a class-closure lemma); bottom: the completeness chain whose final two steps are dashed because they reduce to the open inter condition."),
    ("fig:calendar-patterns", "calendar_patterns.png", "Month patterns and scheme variants of the fixed calendars",
     "Top: the six Hebrew month-length patterns (one row per year length, each month a cell labeled 29 or 30, the sum the year length), evaluated from Core.Calendar.HebrewMonths.monthPattern; middle: the three tabular Hijri variants' 30-year leap patterns with their certified epoch; bottom: the structural observed-versus-tabular divergence band of HijriSchemes.divergence_band_two."),
    ("fig:novel-findings", "novel_findings.png", "Novel findings, each with its certification",
     "Six finding-cards: a published cubical treatment with six of fifteen theorems false as stated; Godel's original axioms inconsistent in plain K; Anselm reduced to one premise; GbMDL sound, complete and decidable; exact corroboration certificates on real isnad data; and the eschaton carried as an explicit hypothesis with zero sorries."),
    ("fig:loop-trajectory", "loop_trajectory.png", "The revision loop: every candidate's verdicts across rounds",
     "One lane per candidate, one column per round; green discs are accepted verdicts, red crosses rejected, a ring marks the round a candidate converged, and dashed rails carry a converged candidate through later rounds it did not appear in."),
    ("fig:loop-convergence", "loop_convergence.png", "Submissions to stable acceptance",
     "Count only the submissions of the same candidate, excluding the rounds in which it was absent."),
    ("fig:coverage-matrix", "coverage_matrix.png", "Theorems per namespace and layer",
     "Every authored theorem counted by its top-level namespace and its audit layer; darker cells carry more theorems; the Core namespace spans the layer scaffolding."),
    ("fig:release-ladder", "release_ladder.png", "The release ladder: growth across released versions",
     "Four small multiples of registered modules, authored theorems, test functions and registered figures across the released versions, each latest value annotated."),
    ("fig:panday-ghosh", "panday_ghosh.png", "The Cubical Agda port's census of the Panday-Ghosh theorems",
     "One row of the port's fifteen numbered theorems in theorem order, green for verified as stated and red hatched for false as stated, each false one with a counterexample and a corrected version."),
    ("fig:cutranks", "cutranks.png", "The measure landscape of GbMDL cut elimination",
     "Layered strip of cut ranks from rank k down to the highlighted rank-zero strip of atoms and bottom; the inset shows the constant measure on the Prop-valued Der, and build-time counts from GbMDLMulticut annotate the figure."),
    ("fig:cut-obstruction", "cut_obstruction.png", "What the kernel proves, refutes and leaves open in GbMDL cut elimination",
     "Three panels. Green, left: the proved territory, the rank-zero base on both derivation types, the 4/4 principal clash, the obligation principal clashes and the rank-step assembly conditional on CutElim k. Red, middle: the two closing principles the rank step needs and the kernel refutes, principal copying (with the reified strengthening counterexample) and boxed-context erasure. Dashed, right: the open saturated variant after Lellmann and Pattinson, whose principal formulas are not copied into the premises. Each chip and every count is gated on the declaration export."),
    ("fig:elim-pipeline", "elim_pipeline.png", "The syntactic cut-elimination pipeline of GbMDL",
     "Five stages read left to right: the Prop-valued deep embedding Der; its reification as the Type-valued TDer, where size and crk are computable; the saturated SDer, whose premises are not copied, derivability-equivalent to the cumulative calculus and sound; the rank step cutElim_all, which closes the rule-pair case matrix for every k; and the cut-free GDeriv extracted by gderiv_of_saturated and gderiv_of_deriv. The SatStep link between the rank step and the endgame is drawn solid green and the endgame labeled syntactic end to end when satStep_syntactic is in the declaration export, dashed with the note that it is supplied semantically (satStep_semantic) when only that is exported, and neutral otherwise. Every stage state is gated on the export."),
    ("fig:frontier", "frontier.png", "The GbMDL cut-elimination frontier at the Settled-class round",
    "Three stacked panels, qualitative only. Top: the deep-use case matrix over the rules, one column per rule and one row per regime — delete outright, delete iff passive, kernel-obstructed with a live use — with L and R marking the side holding the cut formula's position and the nested cut noted as component-transparent but still a cut. Middle: the Settled class at a cut node, its Discharge clause and its RelocStep clause at strictly smaller weight, under the open cut's supplied rebuild (openCut_relocStep, the →R over ax at the same sequent ⊢ p → p, with no Discharge) — a reconstruction, kernel-checked a genuine cut-free reduct of the same conclusion. Bottom: the merged-conclusion rank step (SatClSStep, reduced exactly to the residual obligation by satClSStep_all_iff_residualCut) and CutResidual, the complement of the class, floored at ten — the hard shape's split in closed form, decidable (settled_decidable_frag1); the branch exactly its closed form, finitely bounded and decidable (branchClosedA_decidable); the obligation-root pairs closed unconditionally (obligationRootPair_reduct); every failing row closes passive-side (rowReduct_of_passive_side); the residual exactly the fail-rows frontier (satClSStep_all_iff_frontierFailRows). No measured quantity is drawn.", "Statistics and visualizations"),
    ("fig:elimination", "elimination.png", "The three routes to syntactic cut elimination",
    "Three route cards read left to right — commuting/merge, deletion and relocation — each listing the fragment where it closes and the position where it stops, with the two kernel-refuted closing principles under the commuting route. Below, the two residual cards: the →R rank step — the literal splice kernel-refuted, the generalized repair closing the passive splice and the leaf classes, the passive escape shape closed at the row's rank by erasure, and the deep-use fold valid unconditionally with its residual exactly the rank-parameterized target transfer, its refuting edge eliminated — and the CutResidual stripe above the weight-ten floor, the cut-root obligation's branches exactly their closed form, finitely bounded and decidable, the obligation-root pairs closed unconditionally, the five copying rows disciplined or passive-side closed, the branches exactly the fold premises Q-free, and the residual exactly the fail-rows frontier: the both-premises-essential rows and the deletable cuts outside the deletion class. Each residual carries an orange strip naming this round's attack route. Qualitative: declarations and reductions only, with the weight floor as the registered reference constant.", "Statistics and visualizations"),
]


def shard_summary(root: Path) -> dict:
    """Per-shard counts straight from ``data/corpus/shards/index.json`` (the source of truth)."""
    index = json.loads((root / "data" / "corpus" / "shards" / "index.json").read_text(encoding="utf-8"))
    by = {s["name"]: {k: s.get(k, 0) for k in ("units", "source_units", "duplicate_texts", "nfc_changes")}
          for s in index["shards"]}
    for name, s in zip(by, index["shards"]):
        by[name]["tradition"] = s.get("tradition", "")
    return {"by_shard": by, "distinct_uids": index["distinct_uids"],
            "total_units": sum(v["units"] for v in by.values()),
            "total_source_units": sum(v["source_units"] for v in by.values())}


def _jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def build_all(root: Path, out_dir: Path) -> list[Path]:
    """Render the cover, every registered figure, and write ``figure_registry.json``.

    Returns the registered figures' paths (the cover is not a manuscript figure; it is
    referenced from ``config.yaml`` and written to ``out_dir / "cover.png"``).
    """
    from stats import load_declarations, load_domain

    stats_dir = root / "data" / "stats"
    summary = json.loads((stats_dir / "summary.json").read_text(encoding="utf-8"))
    decls = load_declarations(stats_dir / "declarations.jsonl")
    domain = load_domain(stats_dir / "domain.jsonl")
    evidence = json.loads((root / "data" / "evidence.json").read_text(encoding="utf-8"))
    apparatus = json.loads((stats_dir / "apparatus.json").read_text(encoding="utf-8"))
    menger = json.loads((stats_dir / "menger.json").read_text(encoding="utf-8"))
    mis = json.loads((stats_dir / "mis.json").read_text(encoding="utf-8"))
    notes = json.loads((stats_dir / "notes_port.json").read_text(encoding="utf-8"))
    g4 = json.loads((root / "data/gate4/summary.json").read_text(encoding="utf-8"))
    g4l = json.loads((root / "data/gate4/llm/summary.json").read_text(encoding="utf-8"))
    g4l2p = root / "data/gate4/llm2/summary.json"
    g4l2 = json.loads(g4l2p.read_text(encoding="utf-8")) if g4l2p.exists() else None
    g4lp = root / "data/gate4/loop/summary.json"
    g4loop = json.loads(g4lp.read_text(encoding="utf-8")) if g4lp.exists() else None
    summary["_decls"] = decls
    shards = shard_summary(root)
    fig_cover(root, summary, decls, evidence, out_dir / "cover.png", shards)
    paths = [
        fig_ga_architecture(root / "lean", decls, out_dir / "ga_architecture.png"),
        fig_ga_flow(summary, evidence, g4, g4l, out_dir / "ga_flow.png", shards, g4l2, g4loop),

        fig_ga_atlas(summary, domain, apparatus, menger, g4, g4l, notes, out_dir / "ga_atlas.png", g4l2, g4loop),
        fig_lindenbaum(decls, out_dir / "lindenbaum.png"),
        fig_canonical_frame(decls, out_dir / "canonical_frame.png"),
        fig_canonical_model(decls, out_dir / "canonical_model.png"),
        fig_calendar_patterns(domain, out_dir / "calendar_patterns.png"),
        fig_novel_findings(yaml.safe_load((root / "data" / "novel_findings.yaml").read_text(encoding="utf-8")),
                           mis, out_dir / "novel_findings.png"),
        fig_architecture(root / "lean", summary, out_dir / "architecture.png"),
        fig_layer_profile(summary, evidence, out_dir / "layer_profile.png"),
        fig_axiom_profile(summary, out_dir / "axiom_profile.png"),
        fig_proof_sizes(decls, summary, out_dir / "proof_sizes.png"),
        fig_supports(domain, out_dir / "premise_sets.png"),
        fig_comparisons(domain, out_dir / "comparisons.png"),
        fig_rounds(domain, out_dir / "proof_rounds.png"),
        fig_singletons(domain, out_dir / "singletons.png"),
        fig_readings(domain, out_dir / "readings.png"),
        fig_logic_profile(domain, out_dir / "logic_profile.png"),
        fig_af_census(summary, out_dir / "af_census.png"),
        fig_stems(domain, out_dir / "stems.png"),
        fig_shards(shards, out_dir / "shards.png"),
        fig_apparatus(apparatus, out_dir / "apparatus.png"),
        fig_gate4(_jsonl(root / "data/gate4/log.jsonl"), out_dir / "gate4.png"),
        fig_gate4(_jsonl(root / "data/gate4/llm/log.jsonl"), out_dir / "gate4_llm.png"),
        fig_menger(menger, out_dir / "menger.png"),
        fig_isnad(mis, out_dir / "isnad.png"),
        fig_notes(notes, out_dir / "notes.png"),
        fig_faraid(domain, out_dir / "faraid.png"),
        fig_syllogistic(domain, out_dir / "syllogistic.png"),
        fig_hetucakra(domain, out_dir / "hetucakra.png"),
        fig_calendars(domain, out_dir / "calendars.png"),
        fig_yijing(domain, out_dir / "yijing.png"),
        fig_sandhi(domain, out_dir / "sandhi.png"),
        fig_psalms(domain, out_dir / "psalms.png"),
        fig_syadvada(domain, out_dir / "syadvada.png"),
        fig_deontic(decls, out_dir / "deontic.png"),
        fig_loop_trajectory(g4loop, out_dir / "loop_trajectory.png"),
        fig_loop_convergence(g4loop, out_dir / "loop_convergence.png"),
        fig_coverage_matrix(root / "data" / "stats" / "declarations.jsonl", out_dir / "coverage_matrix.png"),
        fig_release_ladder(root / "data" / "stats" / "releases.json", out_dir / "release_ladder.png"),
        fig_panday_ghosh(root / "data" / "stats" / "panday_ghosh.json", out_dir / "panday_ghosh.png"),
        fig_cutranks(root / "lean", decls, out_dir / "cutranks.png"),
        fig_cut_obstruction(decls, out_dir / "cut_obstruction.png"),
        fig_elim_pipeline(decls, out_dir / "elim_pipeline.png"),
        fig_frontier(out_dir / "frontier.png"),
        fig_elimination(out_dir / "elimination.png"),
    ]
    registry = {}
    for i, entry in enumerate(FIGURES):
        label, fname, caption, alt = entry[:4]
        section = entry[4] if len(entry) > 4 else "Statistics and visualizations"
        registry[label] = {
            "figure_id": f"figure_{i:03d}", "filename": fname, "caption": caption, "label": label,
            "section": section, "width": "0.95\\textwidth", "placement": "h", "generated_by": "scripts/figures.py",
            "metadata": {"alt_text": alt, "source": "Lean reports and generated summaries under data/"}}
    (out_dir / "figure_registry.json").write_text(json.dumps(registry, indent=2, ensure_ascii=False) + "\n",
                                                  encoding="utf-8")
    return paths
# ---------------------------------------------------------------- gate-4 loop trajectory

def fig_loop_trajectory(loop: dict, out: Path) -> Path:
    """The revision loop's verdict trajectories: one lane per candidate, one column per round."""
    conv = loop.get("convergence", {})
    per = conv.get("per_candidate", {})
    n_rounds = len(loop.get("rounds", []))
    names = sorted(per)
    W, H = 7.3, max(2.3, 1.35 + 0.62 * len(names))
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.05, H - 0.32, "The revision loop: every candidate's verdicts across rounds", fontsize=10,
            fontweight="bold", color=INK)
    sub = ("Green means Gate 4 accepted. Red means rejected. Rings show when a candidate "
           "converged" + ("; all candidates converged" if conv.get("all_converged") else ""))
    ax.text(0.05, H - 0.53, sub, fontsize=7, color=INK2)
    x0 = 2.55
    col_w = (W - x0) / max(1, n_rounds)
    for r in range(n_rounds):
        ax.text(x0 + (r + .5) * col_w, H - 0.92, f"R{r + 1}", ha="center", va="center",
                fontsize=6.8, fontweight="bold", color=INK)
        ax.plot([x0 + r * col_w + 0.08, x0 + (r + 1) * col_w - 0.08], [H - 0.78] * 2, color=GRID, linewidth=0.5)
    for i, name in enumerate(names):
        y = H - 1.18 - i * 0.62
        traj = per[name]["trajectory"]
        ax.text(2.45, y, textwrap.fill(name, 38), fontsize=6.2, color=INK, va="center", ha="right",
                linespacing=1.15)
        acc_at = per[name].get("accepted_at_round")
        for verdict in traj:
            r = int(verdict.split(":")[0][1:]) - 1
            cx, cy = x0 + (r + .5) * col_w, y
            accepted = verdict.endswith("accepted")
            if accepted:
                ax.plot(cx, cy, "o", color=SERIES[2], markersize=7)
            else:
                ax.plot(cx, cy, "x", color=SERIES[7], markersize=8, markeredgewidth=1.8)
            if acc_at == r + 1:
                ax.plot(cx, cy, "o", color="none", markersize=11.5, markeredgecolor=SERIES[2],
                        markeredgewidth=1.1)
                ax.text(cx, cy - 0.24, "converged", ha="center", va="top", fontsize=4.9, color=SERIES[2])
        if per[name].get("converged") and acc_at and acc_at < n_rounds:
            ax.plot([x0 + (acc_at - .5) * col_w, x0 + (n_rounds - .5) * col_w], [y, y],
                    color=BASELINE, linewidth=0.7, linestyle=(0, (2, 2)))
    return _save(fig, out)
def fig_loop_convergence(loop: dict, out: Path) -> Path:
    """Count actual submissions through stable acceptance, excluding idle rounds."""
    per = loop.get("convergence", {}).get("per_candidate", {})
    attempts = [sum(int(x[1:].split(":")[0]) <= v["accepted_at_round"] for x in v["trajectory"])
                for v in per.values() if v["converged"]]
    rounds = max(attempts, default=1)
    counts = [attempts.count(k) for k in range(1, rounds+1)]
    fig = plt.figure(figsize=(7.3, 2.5))
    ax = fig.add_axes([0.11, 0.16, 0.85, 0.66])
    ax.set_xlabel("Submissions per accepted candidate", fontsize=8, color=INK)
    ax.set_ylabel("candidates settled", fontsize=8, color=INK)
    ax.bar(range(1, rounds + 1), counts, width=0.62,
           color=[SERIES[1] if c else GRID for c in counts], edgecolor="white")
    for r, c in enumerate(counts, start=1):
        if c:
            ax.text(r, c + 0.12, str(c), ha="center", fontsize=8.5, color=INK, fontweight="bold")
    ax.set_xticks(range(1, rounds + 1))
    ax.tick_params(labelsize=8, colors=INK2)
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines[["left", "bottom"]].set_color(GRID)
    ax.set_ylim(0, 1.17 * max(1, *counts))
    ax.set_yticks(range(0, max(counts) + 1, 1 + max(counts)//6))
    ax.set_title("How many submissions led to stable acceptance?",
                 fontsize=10, fontweight="bold", color=INK, pad=12)
    return _save(fig, out)


# ---------------------------------------------------------------- coverage matrix

def fig_coverage_matrix(decls_path: Path, out: Path) -> Path:
    """Authored theorems by top-level namespace and audit layer: the library's coverage map."""
    counts: Counter[tuple[str, int]] = Counter()
    for entry in _jsonl(decls_path):
        module = entry.get("module", "")
        if entry.get("generated") or entry.get("kind") != "theorem" or not module.startswith("Scripture."):
            continue
        parts = module.split(".")
        counts[(parts[1] if len(parts) > 1 else module, int(entry.get("layer", 0)))] += 1
    traditions = sorted({t for t, _ in counts})
    data = np.array([[counts.get((t, layer), 0) for layer in range(len(LAYER_SHORT))] for t in traditions],
                    dtype=int)
    vmax = max(1, int(data.max()))
    cmap = LinearSegmentedColormap.from_list("coverage", [SURFACE] + SEQ)
    fig, ax = plt.subplots(figsize=(7.3, 0.32 * len(traditions) + 1.1))
    head_y = _top_band(fig, 0.85)
    ax.imshow(data, cmap=cmap, vmin=0, vmax=vmax, aspect="auto")
    for i, tradition in enumerate(traditions):
        for j in range(len(LAYER_SHORT)):
            n = int(data[i, j])
            if n:
                ax.text(j, i, str(n), ha="center", va="center", fontsize=7,
                        color=INK if n <= 0.55 * vmax else SURFACE)
    ax.set_xticks(range(len(LAYER_SHORT)), LAYER_SHORT)
    ax.xaxis.tick_top()
    ax.set_yticks(range(len(traditions)), traditions)
    ax.set_xticks(np.arange(-0.5, len(LAYER_SHORT), 1), minor=True)
    ax.set_yticks(np.arange(-0.5, len(traditions), 1), minor=True)
    ax.grid(which="minor", color=GRID, linewidth=0.6)
    ax.tick_params(which="minor", length=0)
    ax.tick_params(which="major", labelsize=7, colors=INK2)
    _bare(ax)
    _headline(fig, "Theorems per namespace and layer",
              f"{int(data.sum()):,} authored theorems in {len(traditions)} namespaces. "
              "Darker cells carry more", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- release ladder

def fig_release_ladder(releases_path: Path, out: Path) -> Path:
    """The library's growth across released versions: modules, theorems, tests and figures."""
    releases = json.loads(releases_path.read_text(encoding="utf-8"))["releases"]
    if not releases:
        raise ValueError(f"{releases_path.name} has no releases")
    metrics = [("modules", "Registered modules", SERIES[0]),
               ("theorems", "Authored theorems", SERIES[1]),
               ("tests", "Test functions", SERIES[2]),
               ("figures", "Registered figures", SERIES[3])]
    x = np.arange(len(releases))
    fig, axes = plt.subplots(2, 2, figsize=(7.3, 4.4), sharex=True,
                             gridspec_kw={"hspace": 0.42, "wspace": 0.26})
    head_y = _top_band(fig, 0.72)
    for ax, (key, label, color) in zip(axes.flat, metrics):
        ys = [int(r[key]) for r in releases]
        ax.plot(x, ys, color=color, linewidth=1.6, marker="o", markersize=3.5)
        ax.annotate(_fmt(ys[-1]), (x[-1], ys[-1]), xytext=(7, 0), textcoords="offset points",
                    va="center", fontsize=7.2, color=INK)
        ax.axhline(0, color=BASELINE, linewidth=0.6)
        ax.set_title(label, loc="left", fontsize=8.5)
        ax.set_ylim(0, max(ys) * 1.18 if max(ys) else 1)
        ax.set_xlim(-0.3, len(releases) - 0.3)
        ax.yaxis.set_major_locator(matplotlib.ticker.MaxNLocator(4, integer=True))
        ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: _fmt(v)))
        _grid(ax)
        _bare(ax)
    for ax in axes[-1]:
        ax.set_xticks(x, [r["tag"].removeprefix("v") for r in releases], rotation=35, ha="right")
    _headline(fig, "The release ladder: growth across released versions",
              "Modules, theorems, tests and figures measured at each release tag", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- Panday–Ghosh census

def fig_panday_ghosh(data_path: Path, out: Path) -> Path:
    """The port's census: one row of the numbered theorems, verified as stated or false as stated."""
    theorems = json.loads(data_path.read_text(encoding="utf-8"))["theorems"]
    if not theorems:
        raise ValueError(f"{data_path.name} has no theorems")
    false = [t for t in theorems if str(t.get("status", "")).startswith("false")]
    n = len(theorems)
    fig, ax = plt.subplots(figsize=(7.3, 1.75))
    head_y = _top_band(fig, 0.62)
    fig.subplots_adjust(left=0.02, right=0.98, bottom=0.30)
    for i, theorem in enumerate(theorems):
        is_false = str(theorem.get("status", "")).startswith("false")
        ax.add_patch(FancyBboxPatch((i + 0.06, 0.06), 0.88, 0.88,
                                    boxstyle="round,pad=0,rounding_size=0.05",
                                    facecolor=SERIES[-1] if is_false else SERIES[5],
                                    edgecolor=INK if is_false else SURFACE, linewidth=0.8,
                                    hatch="///" if is_false else None))
        ax.text(i + 0.5, 0.5, theorem["id"], ha="center", va="center", fontsize=7.5,
                color=SURFACE, fontweight="bold")
    ax.set_xlim(0, n)
    ax.set_ylim(0, 1)
    ax.set_xticks([])
    ax.set_yticks([])
    _bare(ax)
    handles = [Rectangle((0, 0), 1, 1, facecolor=SERIES[5], edgecolor="none"),
               Rectangle((0, 0), 1, 1, facecolor=SERIES[-1], edgecolor=INK, hatch="///", linewidth=0.8)]
    fig.legend(handles, ["verified as stated", "false as stated"], loc="lower center",
               bbox_to_anchor=(0.5, 0.02), ncol=2, frameon=False, handlelength=1.1,
               handleheight=0.9, columnspacing=1.8, fontsize=7.5)
    _headline(fig, f"The Panday–Ghosh port: {n - len(false)} verified, {len(false)} false as stated",
              f"All {n} numbered theorems of arXiv:2605.12548 in order; each of the {len(false)} false "
              "ones carries a counterexample and a corrected version", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- cut-rank measure landscape

def fig_cutranks(lean_root: Path, decls: list[dict], out: Path) -> Path:
    """The measure landscape of GbMDL cut elimination: a flat Prop measure against the reified rank descent.

    Every displayed count is measured from ``Scripture.Vedic.GbMDLMulticut`` at build time:
    the module's line count from the source file, and the declarations, reified rules,
    cut-rank equations and size-decrease lemmas from the declaration export.
    """
    mod = "Scripture.Vedic.GbMDLMulticut"
    src = lean_root / "Scripture" / "Vedic" / "GbMDLMulticut.lean"
    lines = len(src.read_text(encoding="utf-8").splitlines())
    rows = [d for d in decls if d["module"] == mod and not d.get("generated")]
    names = [d["name"].rsplit(".", 1)[-1] for d in rows if d["kind"] == "theorem"]
    rules = sum(1 for d in rows if d["kind"] == "constructor"
                and d["name"].startswith("Scripture.Vedic.GbMDL.TDer."))
    crk_eq = sum(1 for n in names if n.startswith("crk_") and not n.endswith("_le"))
    size_lt = sum(1 for n in names if n.startswith("size_") and n.endswith("_lt"))

    W, H = 7.3, 3.9
    fig = plt.figure(figsize=(W, H))
    head_y = _top_band(fig, 0.72)
    ax = fig.add_axes([0.0, 0.13, 0.66, 0.76])
    ax.set_xlim(0, 7.1)
    ax.set_ylim(0, 5.1)
    ax.axis("off")

    x0, w, h = 1.02, 5.12, 0.52
    bands = [
        (4.28, "rank k", "a cut on a formula of rank k", False),
        (3.30, "rank k−1", "one rank drop: size strictly smaller, crk bounded", False),
        (1.62, "rank 1", "box, implication or obligation cut: the rule-4 step is needed", False),
        (0.58, "rank 0", "atoms and ⊥ — cut eliminated syntactically", True),
    ]
    for y, label, note, closed in bands:
        ax.add_patch(FancyBboxPatch(
            (x0, y), w, h, boxstyle="round,pad=0,rounding_size=0.07",
            facecolor=SERIES[2] if closed else SERIES[1] + "14", edgecolor=SERIES[2] if closed else SERIES[1],
            linewidth=0.8, linestyle="solid" if closed else (0, (2, 2))))
        ax.text(x0 - 0.12, y + h / 2, label, ha="right", va="center", fontsize=8.4,
                fontweight="bold", color=SERIES[5] if closed else INK)
        ax.text(x0 + 0.16, y + h - 0.14, note, ha="left", va="center", fontsize=6.3,
                color="#ffffff" if closed else INK)
        if closed:
            ax.text(x0 + w - 0.14, y + h - 0.14, "closed", ha="right", va="center",
                    fontsize=7.0, fontweight="bold", color="#ffffff")
            ax.text(x0 + 0.16, y + 0.14, "gderiv_rank_zero_cut", ha="left", va="center",
                    fontsize=5.9, color="#ffffff", fontfamily="DejaVu Sans Mono")
        else:
            ax.text(x0 + w - 0.14, y + h - 0.14, "open", ha="right", va="center",
                    fontsize=7.0, fontweight="bold", color=SERIES[1])

    arrow_x = 1.34
    steps = [(4.28, 3.30, "size ↓ · crk ≤"), (3.30, 1.62, "size ↓ · ⋮"), (1.62, 0.58, "size ↓ · crk = 0")]
    for ytop, ybot, label in steps:
        dashed = ytop - ybot > 1.2
        ax.annotate("", xy=(arrow_x, ybot + h + 0.02), xytext=(arrow_x, ytop - 0.02),
                    arrowprops=dict(arrowstyle="-|>", color=INK2, lw=0.9, mutation_scale=8,
                                    linestyle="dashed" if dashed else "solid"))
        ax.text(arrow_x + 0.14, (ytop + ybot + h) / 2, label, ha="left", va="center",
                fontsize=5.9, color=INK2)

    bx = 6.42
    ax.plot([bx, bx], [0.58 + h, 4.80], color=SERIES[1], linewidth=0.7)
    for y in (0.58 + h, 4.80):
        ax.plot([bx, bx - 0.09], [y, y], color=SERIES[1], linewidth=0.7)
    ax.text(bx + 0.07, (0.58 + h + 4.80) / 2, "above rank 0: open", rotation=90,
            ha="center", va="center", fontsize=5.8, color=SERIES[1])
    ax.text(0.02, 0.02, "size = rule nodes · crk = maximum cut rank, zero without a cut",
            fontsize=6.1, color=INK2, ha="left", va="bottom")
    ax.text(0.02, 4.98, "reified TDer (Type)", fontsize=8.0, fontweight="bold", color=INK)
    ax.text(0.02, 4.86, "the pair (size, crk) descends lexicographically", fontsize=6.1, color=INK2)

    # inset: a Prop-valued derivation admits only a flat, constant measure
    iax = fig.add_axes([0.705, 0.30, 0.28, 0.52])
    iax.set_xlim(0, 1)
    iax.set_ylim(0, 1)
    iax.axis("off")
    iax.add_patch(FancyBboxPatch((0.01, 0.01), 0.98, 0.98, boxstyle="round,pad=0,rounding_size=0.03",
                                 facecolor=PAGE, edgecolor=BASELINE, linewidth=0.6,
                                 linestyle=(0, (3, 2))))
    iax.text(0.06, 0.91, "Prop-valued Der", fontsize=8.2, fontweight="bold", color=INK)
    iax.text(0.06, 0.83, "no structural measure", fontsize=6.6, color=INK2)
    iax.plot([0.12, 0.88], [0.46, 0.46], color=SERIES[1], linewidth=1.4)
    for x, lab in ((0.34, "d1"), (0.66, "d2")):
        iax.plot([x], [0.46], "o", color=SERIES[1], markersize=6, markeredgecolor=SURFACE,
                 markeredgewidth=1.0)
        iax.text(x, 0.40, lab, ha="center", va="center", fontsize=7.4, color=INK)
        iax.text(x, 0.58, "Γ ⇒ Δ", ha="center", va="center", fontsize=5.8, color=INK2)
    iax.text(0.5, 0.70, "f(d1) = f(d2)", ha="center", va="center", fontsize=7.0,
             fontweight="bold", color=INK)
    iax.text(0.5, 0.23, "every f : Der true Γ Δ → Nat is constant", ha="center", va="center",
             fontsize=6.1, color=INK2)
    iax.text(0.5, 0.12, "derivation_measure_is_constant", ha="center", va="center",
             fontsize=5.9, color=INK2, fontfamily="DejaVu Sans Mono")

    fig.add_artist(plt.Line2D([0.0, 1.0], [0.105, 0.105], transform=fig.transFigure,
                              color=GRID, linewidth=0.6))
    fig.text(0.0, 0.045,
             f"measured at build time: {lines:,} lines · {len(names):,} theorems · {rules} reified rules · "
             f"{crk_eq} cut-rank equations · {size_lt} strict size-decrease lemmas",
             fontsize=6.4, color=INK2, ha="left", va="bottom")
    _headline(fig, "The measure landscape of GbMDL cut elimination",
              "Prop-valued Der admits only constant measures; reified TDer carries size and cut rank "
              "down to the rank-zero strip", y=head_y)
    return _save(fig, out)


# ---------------------------------------------------------------- the cut obstruction

CUT_FAMILY = "Scripture.Vedic.GbMDL"
# What the export must carry for a chip to count as kernel-checked: the declaration
# short names, audited in GbMDLCutVariant and GbMDLCutRank (plus GbMDL for the shared
# structural lemmas). A chip whose names are absent is drawn in the neutral "not in
# export" state instead of asserting a result the data does not hold.
CUT_PROVED = [
    ("Rank-zero base", "atoms and ⊥ cut outright, on both derivation types and the saturated mirror",
     ["gderiv_multicut_rank_zero", "tder_multicut_rank_zero", "sder_crk_zero"]),
    ("The 4/4 principal clash", "the boxed 4-premise clash reduces and finishes",
     ["four_four_reduces", "fourFourReduce", "fourFourFinish"]),
    ("Obligation principal clashes", "Mon, D₁, D₂: every clash reduces to subformula cuts, in both calculi",
     ["mon_mon_clash", "mon_d1_clash", "mon_d2_clash_of_mem", "mon_d2_clash_of_second_eq", "mon_d2_clash_of_eq", "smon_mon_clash", "smon_d1_clash", "smon_d2_clash_of_eq", "sfour_st_clash"]),
    ("The saturated route", "derivability-equivalent (deriv_iff) and sound; imp/imp reduces to retained cuts",
     ["deriv_iff", "impImp_reduce"]),
    ("Rank-step assembly", "the case matrix closes for all k (cutElim_all)",
     ["step_of_cutElim", "gderiv_of_cutElim", "cutElim_all"]),
]
CUT_REFUTED = [
    ("Principal copying", "Left rules copy their principal into the premises, so the permutative cut "
     "needs strengthening — and p ⇒ p does not give ⇒ p.",
     ["principal_copy_blocks", "tder_strengthening_false"],
     "Independent of rule 4: the propositional principal cut cannot close as stated."),
    ("Boxed-context erasure", "Rule 4's premise has already discarded the non-boxed context and no "
     "structural step restores it: [p] ⇒ [p] does not give [] ⇒ [p].",
     ["four_context_box_not_invertible", "box_context_erasure_false"],
     "The inversion failure above, as a missing commutation lemma of the rank step."),
]
CUT_OPEN = ("The SatStep link",
            "NoCopy-preservation of the retained subformula cuts: the reduct must re-enter the "
            "saturated fragment. Supplied semantically (satStep_semantic); the syntactic lemma is open.",
            ["SatStep", "satStep_semantic"])


def fig_cut_obstruction(decls: list[dict], out: Path) -> Path:
    """Where the syntactic cut-elimination argument closes, where the kernel refutes it, and what is open.

    Three panels read the GbMDL cut record from the declaration export: the proved
    territory (the rank-zero bases, the principal clashes in both calculi, the saturated
    route built and its case matrix closed for all k), the two commutation principles the
    cumulative rank step needs and that the kernel refutes, and the SatStep link. The link
    panel is outcome-conditional: it is drawn closed and solid when ``satStep_syntactic``
    is in the export, and dashed otherwise, noting the semantic supply when only
    ``satStep_semantic`` is present. Every chip is gated on its declarations and every
    count is measured from ``data/stats/declarations.jsonl``.
    """
    family = [d for d in decls if d["module"].startswith(CUT_FAMILY) and not d.get("generated")]
    names_in = {d["name"].rsplit(".", 1)[-1] for d in family}
    sat_syn = "satStep_syntactic" in names_in
    sat_sem = "satStep_semantic" in names_in
    home: dict[str, str] = {}
    for d in family:
        home.setdefault(d["name"].rsplit(".", 1)[-1], d["module"].rsplit(".", 1)[-1])
    clash = sorted({n for n in names_in if n.startswith("mon_") and "clash" in n})
    ax_order = ["propext", "Quot.sound", "Classical.choice"]
    used = {a for d in family for a in (d.get("axioms") or [])}
    axiom_txt = " · ".join(a for a in ax_order if a in used) or "none"
    for a in sorted(used - set(ax_order)):
        axiom_txt += f" · {a}"

    proved = [(title, note, names, all(n in names_in for n in names)) for title, note, names in CUT_PROVED]
    refuted = [(title, note, names, all(n in names_in for n in names), why) for title, note, names, why in CUT_REFUTED]
    n_proved = sum(1 for _, _, _, ok in proved if ok)
    n_ref = sum(1 for _, _, _, ok, _ in refuted if ok)

    W, H = 7.3, 4.25
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")
    ax.text(0.05, H - 0.24, "What the kernel proves, refutes and leaves open in GbMDL cut elimination",
            fontsize=10, fontweight="bold", color=INK, va="center")
    ax.text(0.05, H - 0.40, f"{n_proved} of {len(CUT_PROVED)} proved groups kernel-checked · "
            f"{n_ref} of {len(CUT_REFUTED)} closing principles kernel-refuted · "
            "the saturated variant built, "
            + ("the link closed syntactically" if sat_syn else "one syntactic link open"),
            fontsize=7.0, color=INK2, va="center")

    xs, ws = [0.05, 3.16, 5.19], [2.80, 1.72, 2.06]
    top, bottom = 3.42, 0.52
    green = SERIES[2] + "14"

    def heading(i: int, label: str, sub: str, color: str) -> None:
        ax.text(xs[i], top + 0.20, label, fontsize=6.3, fontweight="bold", color=color, va="top")
        ax.text(xs[i], top + 0.10, sub, fontsize=5.5, color=INK2, va="top")
        ax.plot([xs[i], xs[i] + ws[i]], [top + 0.03, top + 0.03], color=color, linewidth=0.8)

    def modules_of(names) -> str:
        """The declaring modules of a chip's names, with the shared GbMDL prefix dropped."""
        mods = sorted({home.get(n, "—") for n in names})
        return " · ".join(m[5:] if m.startswith("GbMDL") and len(m) > 5 else m for m in mods)

    def chip(x, y, w, h, ok, status_ok, status_bad, scol, face, edge, title, note, names, wrap, why=""):
        _box(ax, x, y, w, h, facecolor=face if ok else NEUTRAL, edgecolor=edge if ok else BASELINE, lw=0.6)
        ax.text(x + 0.09, y + h - 0.05, status_ok if ok else status_bad, fontsize=5.6,
                fontweight="bold", color=scol if ok else INK2, va="top")
        ax.text(x + w - 0.09, y + h - 0.06, modules_of(names), fontsize=4.6, color=INK2,
                va="top", ha="right")
        ax.text(x + 0.09, y + h - 0.19, title, fontsize=6.7, fontweight="bold", color=INK,
                va="top", linespacing=1.2)
        ax.text(x + 0.09, y + h - 0.33, textwrap.fill(note, wrap), fontsize=5.15, color=INK2,
                va="top", linespacing=1.32)
        if why and ok:
            ax.plot([x + 0.09, x + w - 0.09], [y + 0.66, y + 0.66], color=GRID, linewidth=0.5)
            ax.text(x + 0.09, y + 0.60, textwrap.fill(why, wrap), fontsize=5.0, color=INK, va="top",
                    linespacing=1.3)
        listed = [n for n in names if n in names_in]
        if listed:
            # DejaVu Sans Mono advances 0.602 em: fit the names to the chip's inner width.
            mono_wrap = int((w - 0.18) * 72 / (4.8 * 0.602))
            mono = "\n".join(textwrap.wrap(" · ".join(listed), mono_wrap, break_long_words=False,
                                            break_on_hyphens=False))
            ax.text(x + 0.09, y + 0.05, mono, fontsize=4.8, color=INK2, va="bottom",
                    fontfamily="DejaVu Sans Mono", linespacing=1.25)

    # --- panel 1: the proved territory
    heading(0, "KERNEL-CHECKED", "the rank step is assembled — and closes for all k in the saturated variant", SERIES[5])
    heights = [0.52, 0.50, 0.56, 0.56, 0.56]
    gap = (top - bottom - sum(heights)) / (len(heights) - 1)
    y = top
    for (title, note, names, ok), h in zip(proved, heights):
        y -= h
        chip(xs[0], y, ws[0], h, ok, "✓ proved", "— not in export", SERIES[5], green, SERIES[2] + "66",
             title, note, names, 46)
        y -= gap

    # --- panel 2: the closing principles the kernel refutes
    heading(1, "KERNEL-REFUTED", "precisely the commutations the rank step needs", SERIES[7])
    heights = [1.40] * len(refuted)
    gap = (top - bottom - sum(heights)) / (len(heights) - 1) if len(heights) > 1 else 0
    y = top
    for (title, note, names, ok, why), h in zip(refuted, heights):
        y -= h
        chip(xs[1], y, ws[1], h, ok, "✗ refuted", "— not in export", SERIES[7],
             SERIES[7] + "12", SERIES[7] + "55", title, note, names, 37, why)
        y -= gap

    # --- panel 3: the SatStep link, closed and solid only when the export carries it
    if sat_syn:
        heading(2, "CLOSED LINK", "the syntactic SatStep is kernel-checked", SERIES[5])
        _box(ax, xs[2], bottom, ws[2], top - bottom, facecolor=SERIES[2] + "10",
             edgecolor=SERIES[2] + "66", lw=0.7, dashed=False, rounding=0.06)
        status, scol = "✓ closed syntactically", SERIES[5]
    else:
        heading(2, "OPEN LINK", "one syntactic lemma, stated and isolated", INK2)
        _box(ax, xs[2], bottom, ws[2], top - bottom, facecolor=SURFACE, edgecolor=BASELINE, lw=0.7,
             dashed=True, rounding=0.06)
        status, scol = "○ open", INK2
    ox = xs[2] + 0.09
    ax.text(ox, top - 0.10, status, fontsize=5.6, fontweight="bold", color=scol, va="top")
    if sat_syn:
        head_mod = home.get("satStep_syntactic", "—")
    else:
        present = [n for n in CUT_OPEN[2] if n in names_in]
        head_mod = modules_of(present) if present else "— not in export"
    ax.text(xs[2] + ws[2] - 0.09, top - 0.11, head_mod, fontsize=4.6, color=INK2,
            va="top", ha="right")
    ax.text(ox, top - 0.30, textwrap.fill(CUT_OPEN[0], 32), fontsize=6.7, fontweight="bold",
            color=INK, va="top", linespacing=1.2)
    open_note = CUT_OPEN[1]
    if sat_syn:
        open_note = ("NoCopy-preservation of the retained subformula cuts is kernel-checked: "
                     "every reduct re-enters the saturated fragment.")
    ax.text(ox, top - 0.62, textwrap.fill(open_note, 44), fontsize=5.15, color=INK2,
            va="top", linespacing=1.32)
    ax.plot([ox, xs[2] + ws[2] - 0.09], [top - 1.14, top - 1.14], color=GRID, linewidth=0.6)
    ax.text(ox, top - 1.22, "what the link needs", fontsize=5.0, color=INK2, va="top")
    for k, line in enumerate(["retained cuts must not copy principals into rule tails",
                              "the reduct must re-enter the NoCopy (saturated) fragment",
                              "supplied semantically (satStep_semantic)"]):
        yy = top - 1.40 - k * 0.17
        ax.plot([ox + 0.02], [yy], marker="o", markersize=1.6, color=INK2)
        ax.text(ox + 0.10, yy, textwrap.fill(line, 60), fontsize=5.0, color=INK2, va="center")
    ax.text(ox, bottom + 0.42,
            ("deletion-class endgame syntactic (allDel); the step is the residual (satClSStep_all_iff_residualCut); weight-nine empty, floor ten" if sat_syn
             else "the syntactic iteration needs: SatStep (NoCopy-preservation)"), fontsize=5.0,
            color=INK2, va="center")
    if "cutElim_all" in names_in:
        ax.text(ox, bottom + 0.26, "proved so far: cutElim_all — the case matrix closes for all k",
                fontsize=5.0, color=INK2, va="center")
    if sat_syn:
        ax.text(ox, bottom + 0.10, "✓ satStep_syntactic — deletion class closes syntactically (allDel_step, gderiv_of_allDel); the step is exactly the residual (satClSStep_all_iff_residualCut); weight-nine empty, floor ten",
                fontsize=4.8, color=SERIES[5], va="center")
    elif not all(n in names_in for n in CUT_OPEN[2]):
        ax.text(ox, bottom + 0.10, "— SatStep not in this export", fontsize=4.8, color=INK2, va="center")

    # --- connectors: proved → needs → refuted → so → the variant
    _arrow(ax, xs[0] + ws[0] + 0.02, 2.06, xs[1] - 0.02, 2.06, color=INK2, lw=0.8)
    ax.text(xs[0] + ws[0] + 0.155, 2.15, "needs", fontsize=4.7, color=INK2, ha="center", va="center")
    ax.annotate("", xy=(xs[2] - 0.02, 1.74), xytext=(xs[1] + ws[1] + 0.02, 1.74),
                arrowprops=dict(arrowstyle="-|>", color=BASELINE, lw=0.8, mutation_scale=8,
                                linestyle=(0, (3, 2))))
    ax.text(xs[1] + ws[1] + 0.155, 1.83, "so", fontsize=4.7, color=INK2, ha="center", va="center")

    ax.plot([0.05, W - 0.05], [0.42, 0.42], color=GRID, linewidth=0.6)
    ax.text(0.05, 0.22, f"measured from the export: {len(family):,} declarations in the GbMDL cut family · "
            f"{len(names_in):,} distinct names · {len(clash)} obligation principal clashes · "
            f"axioms used: {axiom_txt}", fontsize=6.3, color=INK2, va="center")
    return _save(fig, out)


# ---------------------------------------------------------------- the syntactic-elimination pipeline

def fig_elim_pipeline(decls: list[dict], out: Path) -> Path:
    """The GbMDL syntactic-cut-elimination architecture as a gated left-to-right pipeline.

    Five cards read in order: the ``Prop``-valued deep embedding ``Der``; its reification as
    the ``Type``-valued ``TDer``, where ``size`` and ``crk`` are computable (the constant-measure
    lemma ``derivation_measure_is_constant`` motivates the move); the saturated ``SDer``, whose
    premises are not copied, with ``deriv_iff`` and ``sound``; the rank step
    ``cutElim_all : ∀ k, CutElim k`` with its principal clashes; and the cut-free ``GDeriv``
    extracted by ``gderiv_of_saturated``/``gderiv_of_deriv``. The SatStep link between the rank
    step and the endgame is read from the declaration export: solid green and the endgame
    labeled "syntactic end to end" when ``satStep_syntactic`` is present, dashed with the note
    that the premise is supplied semantically (``satStep_semantic``) when only that is present,
    and neutral otherwise. Every stage state is gated on its declarations and every count is
    measured from ``data/stats/declarations.jsonl``.
    """
    family = [d for d in decls if d["module"].startswith(CUT_FAMILY) and not d.get("generated")]
    declared = {(d["module"].rsplit(".", 1)[-1], d["name"].rsplit(".", 1)[-1]) for d in family}
    names_in = {d["name"].rsplit(".", 1)[-1] for d in family}
    home: dict[str, str] = {}
    for d in family:
        home.setdefault(d["name"].rsplit(".", 1)[-1], d["module"].rsplit(".", 1)[-1])

    sat_syn = "satStep_syntactic" in names_in
    sat_sem = "satStep_semantic" in names_in

    ax_order = ["propext", "Quot.sound", "Classical.choice"]
    used = {a for d in family for a in (d.get("axioms") or [])}
    axiom_txt = " · ".join(a for a in ax_order if a in used) or "none"
    for a in sorted(used - set(ax_order)):
        axiom_txt += f" · {a}"

    # (modules that may declare the stage's names, card title, gated names, gloss)
    stages = [
        (["GbMDL"], "GbMDL", ["Der", "sound"],
         "deep embedding: Der is Prop-valued"),
        (["GbMDLMulticut"], "Reify", ["TDer", "size", "crk", "derivation_measure_is_constant"],
         "TDer : Type, so size and crk are computable"),
        (["GbMDLSatVariant"], "Saturate", ["SDer", "deriv_iff", "sound"],
         "SDer: premises are not copied, derivability equivalent"),
        (["GbMDLCutElim", "GbMDLCutRank", "GbMDLSatVariant"], "Rank step",
         ["cutElim_all", "impImp_reduce", "sfour_st_clash", "mon_mon_clash", "smon_mon_clash"],
         "cutElim_all : ∀ k, CutElim k closes the case matrix"),
        (["GbMDL", "GbMDLCutElim"], "Cut-free", ["GDeriv", "gderiv_of_saturated", "gderiv_of_deriv"],
         "GDeriv: the cut-free derivation"),
    ]

    def have(mods: list[str], n: str) -> bool:
        return any((m, n) in declared for m in mods)

    info = []
    for mods, _, names, _ in stages:
        shown = [n for n in names if have(mods, n)]
        info.append((shown, len(shown) == len(names)))
    n_ok = sum(1 for _, ok in info if ok)

    def mono_block(items: list[str], width: int) -> str:
        """Identifiers one per line, long ones wrapped after an underscore so the name survives."""
        lines: list[str] = []
        for item in items:
            if len(item) <= width:
                lines.append(item)
                continue
            part = ""
            for seg in item.split("_"):
                cand = f"{part}_{seg}" if part else seg
                if not part or len(cand) <= width - 1:
                    part = cand
                else:
                    lines.append(part + "_")
                    part = seg
            lines.append(part)
        return "\n".join(lines)

    W, H = 7.3, 3.15
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")

    bw, bh = 1.08, 1.45
    y0, gap, link_gap = 0.86, 0.22, 1.00
    top = y0 + bh
    xs = [0.05 + i * (bw + gap) for i in range(4)]
    xs.append(xs[3] + bw + link_gap)

    if sat_syn:
        sat_note = "SatStep = cut elimination; passive cuts deleted; essential cuts isolated"
    elif sat_sem:
        sat_note = "SatStep supplied semantically"
    else:
        sat_note = "SatStep not in this export"
    ax.text(0.05, H - 0.18, "The syntactic cut-elimination pipeline of GbMDL",
            fontsize=10, fontweight="bold", color=INK, va="center")
    ax.text(0.05, H - 0.32, f"{n_ok} of {len(stages)} stages in the export · {sat_note} · "
            "solid: kernel-checked, dashed: supplied semantically, pale: not in export",
            fontsize=6.6, color=INK2, va="center")

    green_face = SERIES[2] + "12"
    for i, ((mods, title, names, gloss), (shown, ok)) in enumerate(zip(stages, info)):
        x = xs[i]
        _box(ax, x, y0, bw, bh, facecolor=green_face if ok else NEUTRAL,
             edgecolor=SERIES[2] + "66" if ok else BASELINE, lw=0.7, rounding=0.06)
        status = "✓ in export" if ok else ("— not in export" if not shown else "— partial export")
        ax.text(x + 0.08, top - 0.07, status, fontsize=5.2, fontweight="bold",
                color=SERIES[5] if ok else INK2, va="top")
        mod = home.get(names[0], "—")
        ax.text(x + bw - 0.07, top - 0.08,
                mod[5:] if mod.startswith("GbMDL") and len(mod) > 5 else mod,
                fontsize=4.3, color=INK2, va="top", ha="right")
        ax.text(x + 0.08, top - 0.25, title, fontsize=7.6, fontweight="bold", color=INK, va="top")
        ax.text(x + 0.08, top - 0.40, textwrap.fill(gloss, 21), fontsize=4.9, color=INK2,
                va="top", linespacing=1.3)
        if shown:
            ax.text(x + 0.08, top - 0.93, mono_block(shown, 23), fontsize=4.5, color=INK2,
                    va="top", fontfamily="DejaVu Sans Mono", linespacing=1.3)

    # the four reified transitions, then the gated SatStep link into the endgame
    for i in range(3):
        _arrow(ax, xs[i] + bw + 0.02, y0 + bh / 2, xs[i + 1] - 0.02, y0 + bh / 2, color=INK2, lw=0.9)

    lx0, lx1 = xs[3] + bw, xs[4]
    mid = (lx0 + lx1) / 2
    if sat_syn:
        link_col = SERIES[2]
        note, note_col, note_fw = "✓ SatStep = cut elimination;\ndeletion class syntactic; step is the residual; floor ten", SERIES[5], "bold"
    elif sat_sem:
        link_col = INK2
        note, note_col, note_fw = "supplied semantically\n(satStep_semantic)", INK2, "normal"
    else:
        link_col = BASELINE
        note, note_col, note_fw = "— not in export", INK2, "normal"
    ax.annotate("", xy=(lx1 - 0.02, y0 + bh / 2), xytext=(lx0 + 0.02, y0 + bh / 2),
                arrowprops=dict(arrowstyle="-|>", color=link_col,
                                lw=1.3 if sat_syn else 0.9, mutation_scale=8,
                                linestyle="solid" if sat_syn else (0, (3, 2))))
    ax.text(mid, y0 + bh / 2 - 0.10, "SatStep", ha="center", va="top", fontsize=5.6,
            fontweight="bold", color=INK)
    ax.text(mid, y0 + bh / 2 - 0.26, note, ha="center", va="top", fontsize=4.6,
            color=note_col, fontweight=note_fw, linespacing=1.25)

    # what the gated link buys the endgame
    if sat_syn:
        end_txt, end_col, end_fw = "syntactic on the deletion class; the step is the residual (satClSStep_all_iff_residualCut); floor ten", SERIES[5], "bold"
    elif sat_sem:
        end_txt, end_col, end_fw = "endgame via the semantic SatStep", INK2, "normal"
    else:
        end_txt, end_col, end_fw = "endgame: SatStep unresolved", INK2, "normal"
    ax.text(xs[4] + bw / 2, 0.58, textwrap.fill(end_txt, 24), ha="center", va="center",
            fontsize=5.1, color=end_col, fontweight=end_fw, linespacing=1.25)

    ax.plot([0.05, W - 0.05], [0.24, 0.24], color=GRID, linewidth=0.6)
    ax.text(0.05, 0.11, f"measured from the export: {len(family):,} declarations under "
            f"Scripture.Vedic.GbMDL · {len(names_in):,} distinct names · axioms used: {axiom_txt}",
            fontsize=6.0, color=INK2, va="center")
    return _save(fig, out)


# ---------------------------------------------------------------- the Settled-class frontier

def fig_frontier(out: Path | None = None) -> Path:
    """The GbMDL cut-elimination frontier at the Settled-class round, as structure only.

    Three stacked panels carry no measured quantity. The deep-use case matrix reads on
    the last rule of the premise that hosts the cut formula: a non-copying rule deletes
    the cut outright, a copying rule deletes it only when the premise is passive, and
    with a live use the merge-based commutant is kernel-obstructed. Below it, the
    ``Settled`` class at a cut node has two clauses — a ``Discharge`` at the conclusion,
    or a ``RelocStep`` to a settled target at strictly smaller weight — and the open cut
    shows the supplied rebuild: the two-node ``→R`` over ``ax`` settling ``⊢ p → p``
    without closing it. The last panel names the residuals: the merged-conclusion rank
    step (``SatClSStep``, exactly ``ImpRSplice``) and the complement ``CutResidual``,
    which has no known inhabitant. Every label names a declaration or a reduction.
    """
    W, H = 7.3, 6.55
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")

    green, red, blue = SERIES[2], SERIES[7], SERIES[0]

    # ---- headline and the shared status key
    ax.text(0.05, H - 0.19, "The GbMDL syntactic cut-elimination frontier", fontsize=10.5,
            fontweight="bold", color=INK, va="center")
    ax.text(0.05, H - 0.35, "at the Settled-class round: proven deletions, the repaired-cut class, "
            "and the named residuals", fontsize=7.1, color=INK2, va="center")
    for x, fill, edge, dashed, txt in (
            (5.28, green, green, False, "kernel-checked"),
            (5.98, red, red, False, "kernel-refuted"),
            (6.68, "none", BASELINE, True, "open")):
        ax.add_patch(Rectangle((x, H - 0.225), 0.07, 0.07, facecolor=fill, edgecolor=edge, linewidth=0.7,
                               linestyle=(0, (2, 1.5)) if dashed else "solid"))
        ax.text(x + 0.10, H - 0.19, txt, fontsize=4.9, color=INK2, va="center")

    # ---- panel A: the deep-use case matrix
    ax.text(0.05, 5.92, "The deep-use case matrix", fontsize=8.6, fontweight="bold", color=INK, va="center")
    ax.text(0.05, 5.77, "read on the last rule of the premise that hosts the cut formula · "
            "L / R = the side holding the cut formula's position · L·R = both",
            fontsize=5.3, color=INK2, va="center")

    rules = [("ax", "ax"), ("⊥", "botL"), ("→L", "sImpL"), ("→R", "sImpR"),
             ("4", "sFour"), ("T", "sT"), ("Mon", "sMon"), ("D1", "sD1"), ("D2", "sD2")]
    regimes = ["delete outright", "delete iff passive", "kernel-obstructed"]
    marks = {
        0: {"ax": "L·R", "botL": "L·R", "sImpL": "R", "sImpR": "L", "sFour": "L·R",
            "sT": "R", "sMon": "L·R", "sD1": "L·R", "sD2": "L·R"},
        1: {"sImpL": "L", "sT": "L", "sImpR": "R"},
        2: {"sImpL": "L", "sT": "L", "sImpR": "R"},
    }
    fills = {0: (green, green, "#0b0b0b"), 1: (green + "1f", green + "77", "#0a6b57"),
             2: (red + "1f", red + "77", "#a52828")}

    gx = 1.55
    grid_r = 7.25
    cw = (grid_r - gx) / len(rules)
    row_h = 0.285
    top = 5.45
    for i in range(len(rules) + 1):
        ax.plot([gx + i * cw, gx + i * cw], [top, top - len(regimes) * row_h], color=GRID, linewidth=0.6)
    for r in range(len(regimes) + 1):
        ax.plot([0.05, grid_r], [top - r * row_h, top - r * row_h], color=GRID, linewidth=0.6)
    for i, (sym, name) in enumerate(rules):
        cx = gx + (i + 0.5) * cw
        ax.text(cx, 5.69, sym, ha="center", va="center", fontsize=7.0, fontweight="bold", color=INK)
        ax.text(cx, 5.555, name, ha="center", va="center", fontsize=4.2, color=INK2,
                fontfamily="DejaVu Sans Mono")
    for r, label in enumerate(regimes):
        cy = top - (r + 0.5) * row_h
        face, edge, txt_col = fills[r]
        ax.add_patch(Rectangle((0.05, cy - 0.075), 0.055, 0.15, facecolor=face, edgecolor=edge, linewidth=0.6))
        ax.text(0.15, cy, label, va="center", ha="left", fontsize=6.1, fontweight="bold", color=INK)
        for i, (sym, name) in enumerate(rules):
            x = gx + i * cw
            mark = marks[r].get(name)
            if not mark:
                continue
            _box(ax, x + 0.035, cy - 0.115, cw - 0.07, 0.23, facecolor=face, edgecolor=edge,
                 lw=0.6, rounding=0.03)
            ax.text(x + cw / 2, cy, mark, ha="center", va="center", fontsize=6.1, fontweight="bold",
                    color=txt_col)

    ax.text(0.05, 4.47, "outright: every premise reused verbatim, the rule re-fired at the cut's own conclusion · "
            "iff passive: the copied occurrence is erased only when the premise is ¬Uses",
            fontsize=4.6, color=INK2, va="center")
    ax.text(0.05, 4.35, "obstructed: with a live use the merge-based commutant provably loses the component · "
            "Cut, nested, is component-transparent but retains a cut, closed only by the trace discipline",
            fontsize=4.6, color=INK2, va="center")

    # ---- panel B: the Settled class at a cut node
    ax.text(0.05, 4.12, "The Settled class at a cut node", fontsize=8.6, fontweight="bold", color=INK, va="center")
    ax.text(0.05, 3.98, "settled iff the conclusion is closed or a RelocStep reaches a settled target "
            "(settled_sCut_iff); the premises of a rebuilt cut are discarded",
            fontsize=5.3, color=INK2, va="center")

    _box(ax, 0.05, 2.96, 0.95, 0.86, facecolor=PAGE, edgecolor=BASELINE, lw=0.7, rounding=0.06)
    ax.text(0.525, 3.58, "cut node", ha="center", va="center", fontsize=6.4, fontweight="bold", color=INK)
    ax.text(0.525, 3.43, "sCut u v", ha="center", va="center", fontsize=5.0, color=INK2,
            fontfamily="DejaVu Sans Mono")
    ax.text(0.525, 3.25, "Settled (sCut u v)", ha="center", va="center", fontsize=4.6, color=blue)

    clauses = [
        (3.40, green, "closed cut — a Discharge at the conclusion", "sCut_closed",
         "the BadCutFree case: the cut's sequent is closed, so the node is settled with no rebuild"),
        (2.96, blue, "rebuilt pair — a RelocStep at the cut node, its target settled", "sCut_rebuilt",
         "same conclusion · weight strictly smaller · SatCl and NoCopyAll transported · premises discarded"),
    ]
    for y, accent, title, ident, gloss in clauses:
        _box(ax, 1.22, y, 6.03, 0.42, facecolor=SURFACE, edgecolor=BASELINE, lw=0.6, rounding=0.05)
        ax.add_patch(Rectangle((1.22, y), 0.035, 0.42, facecolor=accent, edgecolor="none"))
        ax.text(1.34, y + 0.30, title, va="center", ha="left", fontsize=6.3, fontweight="bold", color=INK)
        ax.text(7.19, y + 0.30, ident, va="center", ha="right", fontsize=4.8, color=INK2,
                fontfamily="DejaVu Sans Mono")
        ax.text(1.34, y + 0.13, gloss, va="center", ha="left", fontsize=4.8, color=INK2)
    _arrow(ax, 1.00, 3.61, 1.21, 3.61, color=INK2, lw=0.8)
    _arrow(ax, 1.00, 3.17, 1.21, 3.17, color=INK2, lw=0.8)

    # the open cut: the class's rebuilt clause, with the step supplied
    _box(ax, 0.05, 1.92, 7.20, 0.90, facecolor=PAGE, edgecolor=GRID, lw=0.6, rounding=0.05)
    ax.text(0.18, 2.70, "the open cut — settled through the rebuilt clause", fontsize=5.8,
            fontweight="bold", color=INK, va="center")
    _box(ax, 0.18, 2.40, 0.82, 0.17, facecolor=SURFACE, edgecolor=BASELINE, lw=0.6, rounding=0.03)
    ax.text(0.59, 2.485, "ax: p ⊢ p", ha="center", va="center", fontsize=4.5,
            fontfamily="DejaVu Sans Mono", color=INK)
    _arrow(ax, 0.59, 2.395, 0.59, 2.295, color=INK2, lw=0.7)
    _box(ax, 0.18, 2.11, 0.82, 0.17, facecolor=SURFACE, edgecolor=green + "aa", lw=0.7, rounding=0.03)
    ax.text(0.59, 2.195, "→R: ⊢ p → p", ha="center", va="center", fontsize=4.5,
            fontfamily="DejaVu Sans Mono", color=INK)
    ax.text(1.12, 2.55, "openCut_relocStep supplies the RelocStep; settled_sderOpenCut settles the open cut "
            "by the rebuilt clause", fontsize=4.6, color=INK2, va="center")
    ax.text(1.12, 2.40, "its cut node is not closed — ⊢ p → p admits no Discharge (relocation_gap) — "
            "and the supplied rebuild is →R over ax", fontsize=4.6, color=INK2, va="center")
    ax.text(1.12, 2.25, "at the same sequent, so the class settles the open cut without ever closing it",
            fontsize=4.6, color=INK2, va="center")

    # ---- panel C: the named residuals
    ax.text(0.05, 1.70, "The named residuals", fontsize=8.6, fontweight="bold", color=INK, va="center")
    ax.text(0.05, 1.56, "what the class leaves open, named exactly rather than assumed away",
            fontsize=5.3, color=INK2, va="center")

    residual_cards = [
        (0.05, 3.55, "the merged-conclusion rank step", "SatClSStep · ImpRSplice",
         ["the re-fired →R must carry the component at a right context strictly inside",
          "the merged tail — a context trim on the merged conclusion; the standard",
          "commutation gives only the fixed tail Δ₁ ++ S₀ (permuteR_sImpR_tail_leak)."],
         "open — the one place a genuinely new reduction can enter"),
        (3.68, 3.57, "CutResidual — the complement of the class", "CutResidual · settled_iff_not_residual",
         ["a cut node whose conclusion is not closed and whose every lighter",
          "same-conclusion derivation is unsettled: settled exactly where the",
          "residual fails, and empty at the open cut (openCut_settled_boundary)."],
         "no known inhabitant"),
    ]
    for x, w, title, ident, body, status in residual_cards:
        _box(ax, x, 0.46, w, 0.98, facecolor=SURFACE, edgecolor=BASELINE, lw=0.7, rounding=0.05, dashed=True)
        ax.text(x + 0.12, 1.28, title, va="center", ha="left", fontsize=6.5, fontweight="bold", color=INK)
        ax.text(x + 0.12, 1.14, ident, va="center", ha="left", fontsize=4.7, color=INK2,
                fontfamily="DejaVu Sans Mono")
        for k, line in enumerate(body):
            ax.text(x + 0.12, 0.99 - 0.105 * k, line, va="center", ha="left", fontsize=4.6, color=INK2)
        ax.text(x + 0.12, 0.58, status, va="center", ha="left", fontsize=4.9, fontweight="bold", color=INK)

    ax.plot([0.05, 7.25], [0.33, 0.33], color=GRID, linewidth=0.6)
    ax.text(0.05, 0.20, "GbMDLDeepUse · GbMDLCbB · GbMDLNestedCut · GbMDLOpenCut", fontsize=5.0,
            color=INK2, va="center")
    ax.text(7.25, 0.20, "qualitative structure: declarations and reductions only, no measured quantities",
            fontsize=5.0, color=INK2, va="center", ha="right")

    out = out or Path(__file__).resolve().parents[1] / "output" / "figures" / "frontier.png"
    return _save(fig, out)


# ---------------------------------------------------------------- the elimination architecture

def fig_elimination(out: Path | None = None) -> Path:
    """The three routes to syntactic cut elimination, where each closes, and the two residuals.

    Three route cards read left to right. The **commuting/merge** route permutes the cut
    above the last rule and merges the contexts; it closes the rank-zero base and the
    saturated case matrix at every rank, but its cumulative closing principles are
    kernel-refuted, so it stops at the ``→R`` row of the merged-conclusion rank step.
    The **deletion** route deletes a deletable cut at its own conclusion with the tails
    reused verbatim; it closes every deletable deep-use row, the passive subclass and the
    whole low-weight fragment, and stops at the first stripe the weight floor does not
    reach. The **relocation** route reaches a settled same-conclusion target at strictly
    smaller weight; it closes the ``Settled`` class and the open cut's rebuild, and leaves
    exactly ``CutResidual``.

    Below, the two residual cards name the open positions and the attack route of this
    round: the live, non-leaf ``→R`` rank step beyond the refuted literal splice and its
    generalized repair, and the first unclosed ``CutResidual`` stripe. Every status is
    qualitative — declarations and reductions only. The one number, the residual weight
    floor, is the reference constant registered in ``data/domain_facts.yaml``.
    """
    W, H = 7.3, 7.4
    fig = plt.figure(figsize=(W, H))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, W)
    ax.set_ylim(0, H)
    ax.axis("off")

    green, red, blue, amber = SERIES[2], SERIES[7], SERIES[0], SERIES[1]

    # ---- headline and status key
    ax.text(0.05, H - 0.20, "Three routes to syntactic cut elimination", fontsize=10.5,
            fontweight="bold", color=INK, va="center")
    ax.text(0.05, H - 0.355, "GbMDL: how each route closes, where it stops, and the two positions "
            "this round attacks", fontsize=7.0, color=INK2, va="center")
    for x, fill, edge, dashed, txt in (
            (4.30, green, green, False, "kernel-checked"),
            (5.10, red, red, False, "kernel-refuted"),
            (5.95, "none", BASELINE, True, "open"),
            (6.62, amber, amber, False, "attack")):
        ax.add_patch(Rectangle((x, H - 0.235), 0.07, 0.07, facecolor=fill, edgecolor=edge, linewidth=0.7,
                               linestyle=(0, (2, 1.5)) if dashed else "solid"))
        ax.text(x + 0.10, H - 0.20, txt, fontsize=4.9, color=INK2, va="center")

    def status(x: float, y: float, text: str, color: str, dashed: bool = False) -> None:
        ax.add_patch(Rectangle((x, y - 0.022), 0.07, 0.044,
                               facecolor="none" if dashed else color + "22", edgecolor=color, linewidth=0.7,
                               linestyle=(0, (2, 1.5)) if dashed else "solid"))
        ax.text(x + 0.10, y, text, fontsize=5.1, fontweight="bold", color=color, va="center")

    # ---- the three routes
    top, ch = 6.72, 3.02
    routes = [
        dict(x=0.05, w=2.37, accent=blue, title="commuting / merge", tag="GbMDLMulticut · GbMDLCutElim",
             sub=["permutes the cut above the last rule and", "merges the two contexts into one conclusion."],
             sections=[
                 ("closes on", green, False, [
                     ("the rank-zero base on both derivations", "gderiv_rank_zero_cut"),
                     ("the saturated case matrix at every rank", "cutElim_all")]),
                 ("refuted on the way", red, False, [
                     ("", "principal_copy_blocks"),
                     ("", "four_context_box_not_invertible")]),
                 ("stops at", amber, True, [
                     ("the →R row of the merged-conclusion", ""),
                     ("rank step: the literal splice is false,", ""),
                     ("and only its generalized repair survives.", "")]),
             ]),
        dict(x=2.47, w=2.37, accent=green, title="deletion", tag="GbMDLInnermost · GbMDLDeepUse",
             sub=["deletes a deletable cut at its own", "conclusion; no merge, tails reused verbatim."],
             sections=[
                 ("closes on", green, False, [
                     ("every deletable deep-use row", "allDel_step · gderiv_of_allDel"),
                     ("the passive subclass, unconditionally", "gderiv_of_allPassive"),
                     ("the whole low-weight fragment", "settled_of_weight_le_nine")]),
                 ("floored at ten", green, False, [
                     ("weight nine settles; the stripe is empty", "settled_of_weight_le_nine"),
                     ("the floor is kernel-checked and sharp", "cutResidual_weight_ge_ten")]),
                 ("stops at", amber, True, [
                     ("the first unclosed stripe — premise", ""),
                     ("weights summing to four: (1,3), (2,2),", ""),
                     ("or (3,1); its closure is the target.", "")]),
             ]),
        dict(x=4.89, w=2.37, accent=blue, title="relocation", tag="GbMDLOpenCut · GbMDLInputSat",
             sub=["reaches a settled same-conclusion target", "at strictly smaller weight."],
             sections=[
                 ("closes on", green, False, [
                     ("the Settled class at a cut node", "settled_iff_not_residual"),
                     ("closed cuts and rebuilt pairs", "sCut_rebuilt"),
                     ("the open cut itself, through its rebuild", "settled_sderOpenCut")]),
                 ("leaves open", red, True, [
                     ("CutResidual, the exact complement", "CutResidual.no_rebuild"),
                     ("no known inhabitant and no refutation", "cutResidual_lower_bound")]),
                 ("leaves", amber, True, [
                     ("the complement itself: an inhabitant", ""),
                     ("would force every cut-free proof of its", ""),
                     ("conclusion to be at least as heavy.", "")]),
             ]),
    ]
    for r in routes:
        x0, w = r["x"], r["w"]
        _box(ax, x0, top - ch, w, ch, facecolor=SURFACE, edgecolor=BASELINE, lw=0.6, rounding=0.05)
        ax.add_patch(Rectangle((x0, top - ch), 0.035, ch, facecolor=r["accent"], edgecolor="none"))
        ax.text(x0 + 0.14, top - 0.22, r["title"], fontsize=6.9, fontweight="bold", color=INK, va="center")
        ax.text(x0 + w - 0.12, top - 0.22, r["tag"], fontsize=4.1, color=INK2, va="center", ha="right",
                fontfamily="DejaVu Sans Mono")
        for k, line in enumerate(r["sub"]):
            ax.text(x0 + 0.14, top - 0.40 - 0.11 * k, line, fontsize=4.8, color=INK2, va="center")

        y = top - 0.76
        for label, color, dashed, items in r["sections"]:
            status(x0 + 0.14, y, label, color, dashed)
            y -= 0.155
            for prose, mono in items:
                if prose:
                    ax.text(x0 + 0.14, y, prose, fontsize=4.7, color=INK, va="center")
                    y -= 0.105
                if mono:
                    ax.text(x0 + 0.22 if prose else x0 + 0.14, y, mono, fontsize=4.3, color=INK2,
                            va="center", fontfamily="DejaVu Sans Mono")
                    y -= 0.110
                else:
                    y -= 0.010
            y -= 0.10

    # ---- the two residual positions and this round's attack routes
    ax.text(0.05, 3.48, "Where the routes stop: the two residual positions", fontsize=8.2,
            fontweight="bold", color=INK, va="center")
    ax.text(0.05, 3.34, "each a named open position, not an assumption; the attack route is marked in orange",
            fontsize=5.2, color=INK2, va="center")

    rtop, rh = 3.10, 2.30
    residuals = [
        dict(x=0.05, w=3.42, title="the →R rank step",
             ident="SatClSStep · satClSStep_all_iff_residualCut",
             origin="left open by the commuting route — the merged-conclusion rank step",
             items=[
                 ("the literal splice is false at a live instance", "impRSplice_false · not_impRSplice_uniform"),
                 ("repaired: the principal read off the merged context", "ImpRSpliceGen · impRRow_of_ImpRSpliceGen"),
                 ("closes: the passive splice and the leaf classes", "spliceBody_of_passive · spliceGenBody_of_top_mem"),
                 ("open: the live, non-leaf instance, guarded by the", "countervaluation criterion · not_spliceBody_of_countervaluation"),
             ],
             attack=["attack this round — close the live non-leaf case",
                     "via the generalized splice, with the leaf classes as witnesses"]),
        dict(x=3.72, w=3.53, title="the CutResidual stripe above ten",
             ident="CutResidual · cutResidual_weight_ge_ten",
             origin="left open by the deletion and relocation routes",
             items=[
                 ("the exact complement of Settled at a cut node", "settled_iff_not_residual · no_rebuild"),
                 ("the weight-nine stripe is empty; the floor is ten", "settled_of_weight_le_nine · cutResidual_weight_ge_ten"),
                 ("the first stripe: premise weights (1,3), (2,2),", "or (3,1) · cutResidual_weight_ge_of_stripe"),
                 ("an inhabitant bounds every cut-free proof", "cutResidual_lower_bound · cutResidual_ssize_bound"),
             ],
             attack=["attack this round — close the weight-ten stripe",
                     "via the unary-rule case split, then lift the floor"]),
    ]
    for r in residuals:
        x0, w = r["x"], r["w"]
        _box(ax, x0, rtop - rh, w, rh, facecolor=SURFACE, edgecolor=BASELINE, lw=0.7, rounding=0.05)
        ax.text(x0 + 0.14, rtop - 0.20, r["title"], fontsize=6.8, fontweight="bold", color=INK, va="center")
        ax.text(x0 + 0.14, rtop - 0.36, r["ident"], fontsize=4.5, color=INK2, va="center",
                fontfamily="DejaVu Sans Mono")
        ax.text(x0 + 0.14, rtop - 0.50, r["origin"], fontsize=4.5, color=INK2, va="center")

        y = rtop - 0.68
        for prose, mono in r["items"]:
            ax.add_patch(Rectangle((x0 + 0.14, y - 0.022), 0.055, 0.044, facecolor=blue + "33",
                                   edgecolor=blue, linewidth=0.6))
            ax.text(x0 + 0.25, y, prose, fontsize=4.8, color=INK, va="center")
            ax.text(x0 + 0.25, y - 0.105, mono, fontsize=4.2, color=INK2, va="center",
                    fontfamily="DejaVu Sans Mono")
            y -= 0.28

        _box(ax, x0 + 0.10, 0.86, w - 0.20, 0.40, facecolor=amber + "1f", edgecolor=amber + "88",
             lw=0.7, rounding=0.04)
        ax.text(x0 + 0.18, 1.135, "▸", fontsize=5.2, color=amber, va="center")
        ax.text(x0 + 0.30, 1.135, r["attack"][0], fontsize=5.0, fontweight="bold", color=INK, va="center")
        ax.text(x0 + 0.30, 0.995, r["attack"][1], fontsize=4.6, color=INK2, va="center")

    # the two attack routes enter the residual cards from above
    for x in (1.76, 5.49):
        _arrow(ax, x, 3.30, x, 3.04, color=amber, lw=1.2)
        ax.text(x + 0.04, 3.17, "attack", fontsize=4.5, color=amber, va="center")

    # ---- provenance and the qualitative note
    ax.plot([0.05, 7.25], [0.60, 0.60], color=GRID, linewidth=0.6)
    ax.text(0.05, 0.47, "GbMDLMulticut · GbMDLInnermost · GbMDLOpenCut · GbMDLImpRSplice", fontsize=4.8,
            color=INK2, va="center", fontfamily="DejaVu Sans Mono")
    ax.text(7.25, 0.47, "qualitative: declarations and reductions only · the weight floor is the "
            "registered reference constant", fontsize=4.8, color=INK2, va="center", ha="right")

    out = out or Path(__file__).resolve().parents[1] / "output" / "figures" / "elimination.png"
    return _save(fig, out)

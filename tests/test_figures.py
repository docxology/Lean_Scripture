"""Figures render from the committed statistics and match the manuscript's references."""

from __future__ import annotations

import json

import pytest
import re
from pathlib import Path

import figures as fg


def test_label_ink() -> None:
    assert fg.label_ink("#f2a600") == "#0b0b0b"
    assert fg.label_ink("#257de0") == "#ffffff"


def test_module_graph_respects_layers(root: Path) -> None:
    layers, edges = fg.module_graph(root / "lean")
    from premises import registry_from_lean

    reg = registry_from_lean((root / "lean/Scripture/Audit/Layers.lean").read_text(encoding="utf-8"))
    assert len(layers) == len(reg.layers) and edges
    assert all(layers[a] <= layers[b] for a, b in edges)
    assert fg.short("Scripture.Core.Logic.FDE") == "Core·Logic.FDE"


def test_build_all(root: Path, tmp_path: Path) -> None:
    paths = fg.build_all(root, tmp_path)
    assert len(paths) == len(fg.FIGURES) >= 12
    assert all(p.exists() and p.stat().st_size > 10_000 for p in paths)
    registry = json.loads((tmp_path / "figure_registry.json").read_text(encoding="utf-8"))
    assert {p.name for p in paths} == {r["filename"] for r in registry.values()}
    manuscript = "\n".join(p.read_text(encoding="utf-8") for p in (root / "docs/manuscript").glob("*.md"))
    referenced = set(re.findall(r"\{#(fig:[\w-]+)", manuscript))
    assert referenced == set(registry)
    declarations = {d["name"] for d in fg._jsonl(root / "data/stats/declarations.jsonl")
                    if d["kind"] == "theorem" and not d["generated"]}
    for label, name in (("canonical-frame", "classFrame_LKuFrame"),
                        ("canonical-model", "LKuCompleteness.completeness")):
        assert name in registry["fig:" + label]["metadata"]["alt_text"]
        assert "Scripture.Vedic.LKuCompleteness." + name.split(".")[-1] in declarations
    for label, entry in registry.items():
        assert entry["metadata"]["alt_text"] and entry["label"] == label
    assert (tmp_path / "cover.png").stat().st_size > 50_000
    assert {entry["section"] for entry in registry.values()} == {"Graphical abstract", "Statistics and visualizations"}


def test_frontmatter_pages_and_cover_are_wired(root: Path) -> None:
    import yaml

    config = yaml.safe_load((root / "docs/manuscript/config.yaml").read_text(encoding="utf-8"))
    pages = config["paper"]["frontmatter"]
    assert len(pages) == 3 and config["paper"]["cover"]["alt"].strip()
    labels = {label for label, *_ in fg.FIGURES}
    page_re = re.compile(r"\A# [^\n]+\n\s*\n!\[.+\]\([^\s)]+\)\{#(fig:[A-Za-z0-9:_-]+)[^}\n]*\}\s*\Z", re.S)
    for name in pages:
        text = (root / "docs/manuscript" / name).read_text(encoding="utf-8")
        m = page_re.fullmatch(text)
        assert m and text.count("![") == 1 and "\n#" not in text and m.group(1) in labels
    assert 0 < config["rendering"]["front_matter_figure_height_fraction"] <= 1


def test_new_domain_figures(root: Path, tmp_path: Path) -> None:
    from stats import load_domain

    domain = load_domain(root / "data/stats/domain.jsonl")
    for fn, name in [(fg.fig_faraid, "faraid.png"), (fg.fig_syllogistic, "syllogistic.png"),
                     (fg.fig_hetucakra, "hetucakra.png")]:
        assert fn(domain, tmp_path / name).stat().st_size > 20_000
    assert fg._frac(12, 24) == "1/2" and fg._words("fullSisters") == "full sisters"


def test_tradition_and_profile_helpers() -> None:
    assert fg.tradition_of("Scripture.Biblical.Theology.Notes.ScottVariantHOML") == "Biblical"
    assert fg.tradition_order({"Zoroastrian", "Biblical", "Core"}) == ["Core", "Biblical", "Zoroastrian"]
    assert fg.profile_of([]) == "no axioms" and fg.profile_of(["propext", "sorryAx"]) == "tracked sorry"
    assert fg.label_ink(fg.PROFILE_COLORS["no axioms"]) == "#0b0b0b"


def test_script_shaping_and_fitting() -> None:
    arr = fg.script_image("בראשית ברא", 6.0)
    assert arr is None or (arr.ndim == 3 and arr.shape[2] == 4 and arr[..., 3].max() > 0)
    latin = fg.fit_words("one two three four five six seven", 6.0, 40)
    assert latin.endswith("…") and latin.startswith("one")
    # Exercise character fitting even on hosts without a CJK font. An
    # unrenderable opening is passed through so the cover can omit it.
    for text in ("abcdefghijklmnop", "道可道非常道名可名非常名"):
        fitted = fg.fit_words(text, 6.0, 20)
        if fg._font_path(text) is None:
            assert text.startswith("道") and fitted == text
            assert fg.script_image(fitted, 6.0) is None
            continue
        assert fitted.endswith(" …") and 2 < len(fitted) < len(text)
        assert text.startswith(fitted[:-2])
        image = fg.script_image(fitted, 6.0)
        assert image is not None and image.shape[1] / 6.0 <= 20
    assert fg.fit_words("short", 6.0, 500) == "short"


def test_font_and_shaping_branches(tmp_path: Path, monkeypatch) -> None:
    font = tmp_path / "font.ttf"
    font.write_bytes(b"x")
    monkeypatch.setattr(fg, "_font_candidates", lambda cjk: [font])
    assert fg._font_path("x") not in (font, None)  # invalid font, valid fallback
    assert fg._font_path("道") is None  # no missing-glyph boxes from DejaVu
    opening = "道可道非常道名可名非常名"
    assert fg.fit_words(opening, 6.0, 20) == opening
    assert fg.script_image(opening, 6.0) is None
    monkeypatch.setattr(fg, "_font_candidates", lambda cjk: [tmp_path / "missing.ttf"])
    assert fg._font_path("x") is not None  # DejaVu fallback
    import PIL.features

    monkeypatch.setattr(PIL.features, "check", lambda feature: False)
    assert fg.script_image("בראשית ברא", 6.0) is None


def test_cover_skips_unrenderable_openings(root: Path, tmp_path: Path, monkeypatch) -> None:
    from stats import load_declarations

    summary = json.loads((root / "data" / "stats" / "summary.json").read_text(encoding="utf-8"))
    decls = load_declarations(root / "data" / "stats" / "declarations.jsonl")
    evidence = json.loads((root / "data" / "evidence.json").read_text(encoding="utf-8"))
    monkeypatch.setattr(fg, "corpus_openings", lambda root: [("ref", "שלום")])
    monkeypatch.setattr(fg, "script_image", lambda *args, **kwargs: None)
    assert fg.fig_cover(root, summary, decls, evidence, tmp_path / "cover.png",
                        fg.shard_summary(root)).exists()


def test_corpus_openings_read_from_shards(root: Path) -> None:
    openings = fg.corpus_openings(root)
    refs = dict(openings)
    index = json.loads((root / "data/corpus/shards/index.json").read_text(encoding="utf-8"))
    assert len(openings) >= len(index["shards"])
    assert refs["Gen.1.1"].startswith("בְּ") and refs["Q 1:1"] and "Lunyu 1.1" in refs
    shards = fg.shard_summary(root)
    assert shards["total_units"] == index.get("total_units", shards["total_units"])
    assert len(shards["by_shard"]) == len(index["shards"])


def test_mosaic_geometry_never_empty() -> None:
    # many traditions with wide labels: the layout tightens until it fits
    cell, rows = fg._mosaic_geometry([40] * 16, 7.1, 2.0, 0.16, [0.8] * 16)
    assert cell > 0 and rows >= 4
    with pytest.raises(ValueError):
        fg._mosaic_geometry([10**6], 0.01, 0.01, 0.16, [5.0])

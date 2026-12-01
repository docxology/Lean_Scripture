#!/usr/bin/env python3
"""Thin orchestrator: deterministic Layer-0 ingestion (CI Gate 1).

Usage::

    python scripts/ingest.py            # regenerate data/corpus + Lean stub
    python scripts/ingest.py --check    # fail if regeneration would change any byte
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
_SRC = ROOT / "src"
if str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

from corpus_ingest import ingest  # noqa: E402

SNAPSHOT = ROOT / "data" / "upstream" / "sample_corpus.json"
OUT_DIR = ROOT / "data" / "corpus"
STUB = ROOT / "lean" / "Scripture" / "Core" / "Corpus" / "Generated" / "Sample.lean"


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if args == ["--check"]:
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            res = ingest(SNAPSHOT, t / "corpus", t / "Sample.lean")
            pairs = [
                (res.blob_path, OUT_DIR / "sample.bin"),
                (res.manifest_path, OUT_DIR / "MANIFEST.sha256"),
                (res.stub_path, STUB),
            ]
            drift = [str(b) for a, b in pairs if not b.exists() or a.read_bytes() != b.read_bytes()]
        if drift:
            print("Gate 1 FAILED: regenerated outputs differ:\n  " + "\n  ".join(drift))
            return 1
        print(f"Gate 1 ok: {res.count} units, blob sha256 {res.blob_sha256}")
        return 0
    if args:
        print(__doc__)
        return 2
    res = ingest(SNAPSHOT, OUT_DIR, STUB)
    print(f"wrote {res.count} units; blob sha256 {res.blob_sha256}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

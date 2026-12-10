"""Check that the Lean shown in the Markdown is copied exactly from the Lean source.

Each ```lean block in README.md and maths/*.md is split at blank lines into pieces. Comment
lines (starting with --) are dropped. Each piece must then occur in a file of lean/, up to white
space. So a statement that a reader checks against the text is the statement that Lean proves.

Also check that the root file imports every Lean file of the library. Lake builds only the files
that the root imports, and the header linter checks only those files.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOCS = [ROOT / "README.md", *sorted((ROOT / "maths").glob("*.md"))]
BLOCK = re.compile(r"^```lean\n(.*?)^```", re.M | re.S)


def squash(text: str) -> str:
    return " ".join(text.split())


def main() -> int:
    files = [p for p in (ROOT / "lean").rglob("*.lean") if ".lake" not in p.parts]
    source = squash(" ".join(p.read_text() for p in files))
    errors = []
    lib = ROOT / "lean"
    imports = set(
        re.findall(r"^public import (\S+)$", (lib / "TimeMonotoneODEs.lean").read_text(), re.M)
    )
    for p in sorted((lib / "TimeMonotoneODEs").rglob("*.lean")):
        module = ".".join(p.relative_to(lib).with_suffix("").parts)
        if module not in imports:
            errors.append(f"lean/TimeMonotoneODEs.lean: does not import {module}")
    for doc in DOCS:
        for block in BLOCK.findall(doc.read_text()):
            for piece in re.split(r"\n\s*\n", block):
                lines = [line for line in piece.splitlines() if not line.lstrip().startswith("--")]
                if squash("\n".join(lines)) and squash("\n".join(lines)) not in source:
                    errors.append(f"{doc.relative_to(ROOT)}: not in lean/: {lines[0].strip()}")
    print("\n".join(errors) or f"statements: every Lean block in {len(DOCS)} files is in lean/")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())

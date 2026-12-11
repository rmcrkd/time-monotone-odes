"""Citations in Markdown, from literature/references.bib, which holds only the cited works.

A citation is a link to the entry's anchor: [Caballero et al. 2013](#caballero2013lamperti).
For each file in maths/, this script checks that every cited key is in the bibliography and
that each link text is the entry's label, and it writes the "References" section at the end
of the file. With --check it changes nothing and fails if a file is not up to date.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIB = ROOT / "literature" / "references.bib"
FILES = sorted((ROOT / "maths").glob("*.md"))
START = "<!-- references: written by scripts/references.py; do not edit -->"
CITE = re.compile(r"\[([^][]+)\]\(#([a-z0-9]+)\)")  # link text holds no bracket

ACCENTS = {
    "'": "\u0301",
    "`": "\u0300",
    '"': "\u0308",
    "^": "\u0302",
    "~": "\u0303",
    "v": "\u030c",
    "c": "\u0327",
    "u": "\u0306",
    "=": "\u0304",
    ".": "\u0307",
}
LETTERS = {"o": "ø", "O": "Ø", "l": "ł", "L": "Ł", "ss": "ß", "ae": "æ", "AE": "Æ", "i": "ı"}


def detex(s: str) -> str:
    """Turn the LaTeX in a field into Unicode text. Math in $...$ is kept."""
    import unicodedata

    def accent(m: re.Match) -> str:
        return unicodedata.normalize(
            "NFC", m.group(2).replace("\\i", "ı").replace("ı", "i") + ACCENTS[m.group(1)]
        )

    s = re.sub(r"\\([" + re.escape("'`\"^~=.") + r"vcu])\s*\{?\\?([A-Za-z])\}?", accent, s)
    s = re.sub(r"\\(ss|ae|AE|o|O|l|L)\b", lambda m: LETTERS[m.group(1)], s)
    s = s.replace("--", "–").replace("\\&", "&")
    parts = re.split(r"(\$[^$]*\$)", s)  # keep math as it is
    return "".join(p if p.startswith("$") else p.replace("{", "").replace("}", "") for p in parts)


def parse(text: str) -> dict[str, dict[str, str]]:
    """Read a BibTeX file whose fields are in braces."""
    entries = {}
    for m in re.finditer(r"@(\w+)\{([^,\s]+),", text):
        i, fields = m.end(), {"type": m.group(1).lower()}
        while True:
            f = re.compile(r"\s*(\w+)\s*=\s*\{").match(text, i)
            if not f:
                break
            depth, j = 1, f.end()
            while depth:
                depth += {"{": 1, "}": -1}.get(text[j], 0)
                j += 1
            fields[f.group(1).lower()] = " ".join(text[f.end() : j - 1].split())
            i = j + 1 if text[j : j + 1] == "," else j
        entries[m.group(2)] = fields
    return entries


def authors(e: dict[str, str]) -> list[str]:
    """Author names as 'First Last'."""
    names = [a.strip() for a in e.get("author", "").split(" and ")]
    return [" ".join(reversed(a.split(", ", 1))) if ", " in a else a for a in names]


def surname(name: str) -> str:
    """The last name; a braced group such as {Abi Jaber} counts as one name."""
    m = re.search(r"(\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}|\S+)$", name)
    return detex(m.group(1) if m else name)


def labels(entries: dict[str, dict[str, str]]) -> dict[str, str]:
    """Author-year labels; a, b, ... are added only where two labels are the same."""
    base = {}
    for key, e in entries.items():
        names = [surname(a) for a in authors(e)]
        who = (
            names[0]
            if len(names) == 1
            else " and ".join(names)
            if len(names) == 2
            else names[0] + " et al."
        )
        base[key] = f"{who} {e.get('year', '')}"
    out = {}
    for key, lab in base.items():
        same = sorted(k for k, v in base.items() if v == lab)
        out[key] = lab + ("abcdefghij"[same.index(key)] if len(same) > 1 else "")
    return out


def link(e: dict[str, str]) -> str:
    if "doi" in e:
        return f"[doi:{e['doi']}](https://doi.org/{e['doi']})"
    if "eprint" in e:
        return f"[arXiv:{e['eprint']}](https://arxiv.org/abs/{e['eprint']})"
    if "url" in e:
        return f"<{e['url']}>"
    return ""


def entry(key: str, e: dict[str, str]) -> str:
    names = [detex(a) for a in authors(e)]
    who = names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and " + names[-1]
    title = detex(e.get("title", ""))
    if e["type"] == "article":
        where = f"*{detex(e['journal'])}*" + (f" {e['volume']}" if "volume" in e else "")
        where += f", {detex(e['pages'])}" if "pages" in e else ""
    elif e["type"] == "book":
        title = f"*{title}*" + (f", {e['edition'].lower()} edition" if "edition" in e else "")
        where = detex(e.get("publisher", ""))
    elif e["type"] == "phdthesis":
        where = "PhD thesis, " + detex(e.get("school", ""))
    else:
        where = detex(e.get("journal") or e.get("note") or "")
    end = "" if title.endswith(("?", "!")) else "."
    parts = [f"{who} ({e.get('year', '')}). {title}{end}", where + "." if where else "", link(e)]
    return f'<a id="{key}" name="{key}"></a>' + " ".join(p for p in parts if p)


def render(path: Path, entries, labs) -> tuple[str, list[str]]:
    text = path.read_text()
    body = text.split(START)[0].rstrip()
    body = re.sub(r"\n## References\s*$", "", body).rstrip()
    errors, cited = [], []
    for m in CITE.finditer(body):
        text_, key = m.groups()
        if key not in entries:
            errors.append(f"{path.name}: {key} is not in references.bib")
        elif text_ != labs[key]:
            errors.append(f"{path.name}: [{text_}](#{key}) should read [{labs[key]}](#{key})")
        elif key not in cited:
            cited.append(key)
    if not cited:
        return body + "\n", errors
    cited.sort(key=lambda k: labs[k])
    refs = "\n\n".join(entry(k, entries[k]) for k in cited)
    return f"{body}\n\n## References\n\n{START}\n\n{refs}\n", errors


def main() -> int:
    check = "--check" in sys.argv
    entries = parse(BIB.read_text())
    labs = labels(entries)
    bad = [k for k, e in entries.items() if not link(e)]
    errors = [f"references.bib: {k} has no DOI, arXiv id or URL" for k in bad]
    if list(entries) != sorted(entries):
        errors.append("references.bib: entries are not in alphabetical order of key")
    cited = {m.group(2) for p in FILES for m in CITE.finditer(p.read_text())}
    errors += [f"references.bib: {k} is not cited; remove it" for k in entries if k not in cited]
    for path in FILES:
        new, errs = render(path, entries, labs)
        errors += errs
        if new != path.read_text():
            if check:
                errors.append(f"{path.name}: references are not up to date")
            else:
                path.write_text(new)
    for e in errors:
        print(e, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())

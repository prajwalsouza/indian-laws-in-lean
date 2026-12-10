#!/usr/bin/env python3
"""Build a standalone explorer from the public source map and model files only."""

import argparse
import json
from pathlib import Path
import re
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "docs" / "index.html"
# The scoped release uses named top-level declarations; reject ambiguous mappings.
DECL = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom)\s+"
    r"([A-Za-z_][\w']*)\b"
)
STOP = re.compile(r"^(?:--|/-|@\[|namespace\b|end\b|section\b|example\b|#)")


def require(condition, error):
    if not condition:
        raise ValueError(error)


def secure_url(url):
    parsed = urlparse(url)
    require(parsed.scheme == "https" and parsed.hostname and not parsed.username
            and not parsed.password, f"Expected HTTPS source: {url}")
    return parsed


def make_bundle():
    modules = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))
    seen = set()
    for module in modules:
        identifier = module["id"]
        require(re.fullmatch(r"[a-z0-9-]+", identifier) and identifier not in seen,
                f"Invalid or duplicate module id: {identifier}")
        seen.add(identifier)
        model = module["model"]
        require(re.fullmatch(r"models/[A-Za-z0-9_]+\.lean", model),
                f"{identifier}: expected a public model path")
        path = ROOT / model
        require(path.resolve() == path, f"Refusing a linked model: {model}")
        lines = path.read_text(encoding="utf-8").splitlines()
        declarations = {}
        for i, line in enumerate(lines):
            if match := DECL.match(line):
                declarations.setdefault(match[1], []).append(i)
        used = set()
        for row in module["mappings"]:
            source = secure_url(row["source"])
            pages = row["physical_pdf_pages"]
            require(pages and pages == sorted(set(pages))
                    and all(type(p) is int and p > 0 for p in pages)
                    and source.fragment == f"page={pages[0]}",
                    f"{identifier}: invalid page locators")
            require(row["provision"] not in used, f"{identifier}: duplicate provision")
            used.add(row["provision"])
            row["declarations"] = []
            for name in row["lean_symbols"]:
                where = declarations.get(name, [])
                require(len(where) == 1, f"{identifier}: declaration {name} not uniquely found")
                start = where[0]
                end = start + 1
                while end < len(lines) and not (DECL.match(lines[end]) or STOP.match(lines[end])):
                    end += 1
                code = "\n".join(lines[start:end]).rstrip()
                row["declarations"].append({
                    "name": name, "from": start + 1, "to": start + len(code.splitlines()),
                    "code": code,
                })
        for ref in module["further_sources"]:
            secure_url(ref["url"])
    require({m["model"] for m in modules}
            == {f"models/{p.name}" for p in (ROOT / "models").glob("*.lean")},
            "Each public model must have a source record")
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if HTML is out of sync")
    args = parser.parse_args()
    modules = make_bundle()
    data = json.dumps(modules, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (ROOT / "scripts" / "explorer.template.html").read_text(encoding="utf-8")
    require(template.count("/*__PUBLIC_SOURCE_MAP__*/") == 1, "Explorer template has no unique data marker")
    page = template.replace("/*__PUBLIC_SOURCE_MAP__*/", data)
    if args.check:
        require(OUT.read_text(encoding="utf-8") == page, "Explorer is stale: run python3 scripts/build_explorer.py")
    else:
        OUT.parent.mkdir(exist_ok=True)
        OUT.write_text(page, encoding="utf-8")
    print(f"{len(modules)} public models, "
          f"{sum(len(m['mappings']) for m in modules)} source mappings, "
          f"{sum(len(r['declarations']) for m in modules for r in m['mappings'])} declarations")
if __name__ == "__main__":
    main()

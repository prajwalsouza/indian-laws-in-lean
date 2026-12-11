"""Rebuild Sonnet's reader against the approved public sources.json only."""
import argparse
import json
from pathlib import Path
import re
from urllib.parse import urldefrag

from public_source_map import make_bundle
from sonnet_outline import outline
from check_three_formats import load as demo_data
from check_format_catalog import load as checked_formats, SOURCE_PDF

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "explorer" / "src"
OUT = ROOT / "docs" / "index.html"
PARTS = {"II": "Citizenship", "III": "Fundamental rights", "IV": "Directive principles", "IVA": "Fundamental duties", "V": "The Union", "VI": "The States",
         "XII": "Finance, property and contracts"}
AREAS = {"parliament": "V", "uncertain-time": "V",
         "convictions-education": "III", "magistrates": "VI",
         "gst": "XII", "net-proceeds": "XII"}
CSS = ("house/design-tokens.css", "house/theme-tokens.css", "house/palettes.css",
       "house/style.css", "explorer.css")
JS = ("house/icons.js", "house/themes.js", "explorer.js")


def read(rel):
    p = SRC / rel
    if p.resolve() != p:
        raise ValueError(f"Unexpected linked asset: {rel}")
    return p.read_text(encoding="utf-8")


def script(rel):
    text = re.sub(r"^import .*?;\n", "", read(rel), flags=re.M)
    return re.sub(r"^export ", "", text, flags=re.M)


def data():
    manifest = make_bundle()
    guide = json.loads(read("guide.json"))
    if set(guide) != {m["id"] for m in manifest}:
        raise ValueError("Plain-English guide must cover only the public models")
    modules, public_links = [], {}
    parts = {k: {"id": k, "name": label, "articles": []} for k,label in PARTS.items()}
    for m in manifest:
        k = m["id"]
        area, group = ("law", m["statute"]) if m["statute"] else ("constitution", AREAS[k])
        if area == "constitution":
            parts[group]["articles"].extend(m["article_labels"])
        code = (ROOT / m["model"]).read_text(encoding="utf-8").rstrip("\n")
        neutral = [d for g in outline(code) for d in g["decls"]]
        mapped = set()
        groups = []
        public_links[k] = {}
        if set(guide[k]) != {r["provision"] for r in m["mappings"]}:
            raise ValueError(f"{k}: guide and source map have different provisions")
        for r in m["mappings"]:
            entries = []
            key = r["provision"]
            entry_guide = guide[k][key]
            if (not isinstance(entry_guide, dict)
                    or set(entry_guide) != {"title", "explain", "keywords"}
                    or not all(isinstance(v, str) and v.strip() for v in entry_guide.values())):
                raise ValueError(f"{k}/{key}: invalid plain-English guide entry")
            for d in r["declarations"]:
                old = next((x for x in neutral if x["line"] == d["from"]), {})
                entries.append({"name": d["name"], "line": d["from"], "end": d["to"],
                                "kind": old.get("kind", "rule"), "about": old.get("about", "")})
                mapped.add(d["from"])
            groups.append({"article": key, "heading": (key if area == "law" else
                ("Articles " if "–" in key else "Article ") + key),
                "pdf": ", ".join(map(str, r["physical_pdf_pages"])),
                "sources": [{"label": f"Official PDF p. {p}",
                             "url": urldefrag(r["source"]).url + f"#page={p}"} for p in r["physical_pdf_pages"]],
                "about": r["scope_and_limits"], "guide": entry_guide,
                "decls": entries, "line": entries[0]["line"]})
            public_links[k][key] = str(entries[0]["line"])
        groups.append({"article": None, "pdf": None, "about": "", "line": 1,
                       "decls": [x for x in neutral if x["line"] not in mapped]})
        modules.append({"id": k, "file": m["model"], "title": m["title"],
          "area": area, "group": group, "articles": m["article_labels"], "range": ", ".join(m["article_labels"]),
          "summary": m["status"], "indexed": True, "open": "", "pages": "",
          "reviews": [], "code": code, "outline": groups, "references": m["further_sources"]})
    articles = {a for m in modules for a in m["articles"]}
    formats = checked_formats()
    form_articles = {x for e in formats for x in e["articles"]}
    def art_key(label):
        m = re.fullmatch(r"(\d+)([A-Z]*)", label)
        return int(m[1]), m[2]
    def part_of(label):
        n = art_key(label)[0]
        if 5 <= n <= 11:
            return "II"
        if 12 <= n <= 35:
            return "III"
        if 36 <= n <= 51:
            return "IVA" if label == "51A" else "IV"
        if 52 <= n <= 151:
            return "V"
        return None
    for part in parts.values():
        part["articles"] = sorted(set(part["articles"]) | {a for a in form_articles if part_of(a) == part["id"]}, key=art_key)

    act_sections = sum(len(m["outline"]) - 1 for m in modules if m["area"]=="law")
    acts = list({m["group"] for m in modules if m["area"]=="law"})
    return {"edition": "Public starter", "built": {},
            "parts": list(parts.values()), "omitted": [],
            "totals": {"covered": len(articles), "articles": len(articles), "publicLabels": len(articles | form_articles), "actSections": act_sections},
            "modules": modules, "findings": [], "reviews": [], "acts": sorted(acts),
            "oldEvidenceRoutes": public_links, "threeFormats": demo_data(),
            "checkedFormats": formats, "constitutionPdf": SOURCE_PDF}


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--check", action="store_true")
    args = arg.parse_args()
    d = data()
    expected = set(m["file"] for m in d["modules"])
    if expected != {p.relative_to(ROOT).as_posix() for p in (ROOT / "models").glob("*.lean")}:
        raise ValueError("Bundle differs from the public model inventory")
    page = read("page.html")
    for marker, value in (
        ("/*__CSS__*/", "\n".join(read(x) for x in CSS)),
        ("/*__DATA__*/", json.dumps(d, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")),
        ("/*__JS__*/", "\n".join(script(x) for x in JS))):
        if page.count(marker) != 1:
            raise ValueError(f"Expected one template marker {marker}")
        page = page.replace(marker, value)
    forbidden = r'(?i)indian-laws-in-lean-private|/Volumes/|/Users/|constitution-pilot/|legal-pilots/|BEGIN [A-Z ]*PRIVATE KEY'
    if re.search(forbidden, page):
        raise ValueError("Private path or package marker in the public HTML")
    if args.check:
        if OUT.read_text(encoding="utf-8") != page:
            raise ValueError("HTML does not match the current public inputs")
    else:
        OUT.write_text(page, encoding="utf-8")
    print(f"{len(d['modules'])} public models; {d['totals']['covered']} article labels; {d['totals']['actSections']} Central Act section")


if __name__ == "__main__":
    main()

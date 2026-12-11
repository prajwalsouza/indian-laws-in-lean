#!/usr/bin/env python3
"""Check links and public metadata for the reviewed three-format catalogue."""
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import urlparse
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
CAT = ROOT / "examples/checked-formats"
SOURCE_PDF = "https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf"
AKN = "{http://docs.oasis-open.org/legaldocml/ns/akn/3.0}"
LRML = "{http://docs.oasis-open.org/legalruleml/ns/v1.0/}"
PRIVATE = re.compile(r"/(?:Users|Volumes|private/tmp)/|(?:file|localhost):|indian-laws-in-lean-private|(?:^|\s)[^\s@]+@[^\s@]+\.(?:com|org|in)(?:\s|$)", re.I | re.M)
ID = re.compile(r"[a-z0-9][a-z0-9-]*\Z")

def need(condition, reason):
    if not condition:
        raise ValueError(reason)

def file_at(directory, name):
    need(re.fullmatch(r"[a-zA-Z0-9_.-]+", name) and not name.startswith("."), f"Invalid artifact name: {name}")
    file = directory / name
    need(file.is_file() and not file.is_symlink(), f"Missing or symlinked public file: {file.name}")
    return file

def read_xml(file):
    b = file.read_bytes()
    need(b"<!" not in b.upper().replace(b"<!--", b""), f"Unexpected XML directive: {file.name}")
    return ET.fromstring(b)

def load():
    data = json.loads((CAT / "catalog.json").read_text())
    need(isinstance(data, list), "Catalogue must be a list")
    ids = set()
    known_akn = {(CAT / e["id"] / file).resolve() for e in data for file in e["akn"]}
    for entry in data:
        keys = {"id", "articles", "title", "summary", "limits", "comparisons", "controls", "pages", "akn", "lrml", "lean"}
        need(keys <= set(entry) <= keys | {"metric"}, f"Unexpected fields in {entry.get('id', 'unknown')}")
        k = entry["id"]
        need(isinstance(k, str) and ID.fullmatch(k) and k not in ids, "Invalid or repeated package id")
        ids.add(k)
        folder = CAT / k
        need(folder.is_dir() and not folder.is_symlink(), f"Invalid package folder: {k}")
        for key in ("title", "summary", "limits"):
            need(isinstance(entry[key], str) and entry[key].strip(), f"{k}: missing {key}")
        need(isinstance(entry["articles"], list) and entry["articles"] and all(re.fullmatch(r"\d+[A-Z]?", a) for a in entry["articles"]), f"{k}: invalid labels")
        need(isinstance(entry["pages"], list) and entry["pages"] and all(type(p) is int and 1 < p < 550 for p in entry["pages"]), f"{k}: invalid PDF pages")
        need(type(entry["comparisons"]) is int and entry["comparisons"] > 0 and type(entry["controls"]) is int and entry["controls"] >= 0, f"{k}: no verified comparison")
        roots = {}
        for file in entry["akn"]:
            a = read_xml(file_at(folder, file))
            need(a.tag == AKN + "akomaNtoso", f"{k}/{file}: not Akoma Ntoso")
            anchors = [n.get("eId") for n in a.iter() if n.get("eId")]
            need(len(set(anchors)) == len(anchors), f"{k}/{file}: duplicate anchors")
            need(any((n.get("href") or "").startswith(SOURCE_PDF) for n in a.iter()), f"{k}/{file}: missing primary link")
            roots[file] = set(anchors)
        need(bool(roots), f"{k}: missing source XML")
        rule = read_xml(file_at(folder, entry["lrml"]))
        need(rule.tag == LRML + "LegalRuleML", f"{k}: wrong LegalRuleML root")
        refs = []
        for source in rule.iter():
            if source.tag not in {LRML + x for x in ("LegalSource", "LegalReference", "Reference")}:
                continue
            link = source.get("sameAs") or source.get("refID") or ""
            if not link or link.startswith(("urn:", "#")):
                continue
            base, sep, frag = link.partition("#")
            if base not in roots:
                target = (folder / base).resolve()
                if target in known_akn and target.is_relative_to(CAT):
                    cross = read_xml(target)
                    roots[base] = {node.get("eId") for node in cross.iter() if node.get("eId")}
            need(sep and frag in roots.get(base, set()), f"{k}: broken rule/source link {link!r}")
            refs.append(link)
        need(refs, f"{k}: no bound source reference")
        file_at(folder, entry["lean"])
        for f in folder.iterdir():
            need(f.is_file() and not f.is_symlink() and (f.suffix in {".xml", ".lean", ".md"} or f.name == "source.json"),
                 f"{k}: unexpected packaged artifact {f.name}")
            need(not PRIVATE.search(f.read_text()), f"{k}: private locator in {f.name}")
    need(ids == {x.name for x in CAT.iterdir() if x.is_dir()}, "Catalogue and artifact directory set disagree")
    return data

if __name__ == "__main__":
    entries = load()
    print(f"{len(entries)} checked packages; {len({a for e in entries for a in e['articles']})} article labels; all public links checked")

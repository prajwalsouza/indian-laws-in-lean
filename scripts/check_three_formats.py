#!/usr/bin/env python3
"""Replay this one public XML profile and compare its three examples with Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / "examples/three-formats"
AKN = "http://docs.oasis-open.org/legaldocml/ns/akn/3.0"
LRML = "http://docs.oasis-open.org/legalruleml/ns/v1.0/"
RULE = "http://ruleml.org/spec"
NS = {"akn": AKN, "lrml": LRML, "ruleml": RULE}
PRED = "urn:ill:predicate:"
SOURCE_3 = "art_100__subsec_3"
SOURCE_4 = "art_100__subsec_4"
AKN_HASH = "8fb65e4f4f8065ee1ef766898acb348280468e6126f378409abbabe56d2f1a99"
def require(ok, why):
    if not ok:
        raise ValueError(why)
def parse(data):
    require(b"<!" not in data, "Unexpected XML declaration")
    return ET.fromstring(data)
def read_atoms(container):
    require(container is not None, "Missing rule expression")
    output = []
    for atom in container:
        if atom.tag != "{" + RULE + "}Atom":
            raise ValueError("Unsupported rule atom")
        rel = atom.find("ruleml:Rel", NS)
        require(rel is not None and rel.get("iri", "").startswith(PRED), "Unbound predicate")
        args = tuple(x.text for x in atom.findall("ruleml:Var", NS))
        require(len(atom) == 1 + len(args) and all(x in {"P", "M"} for x in args), "Unbound variable")
        output.append((rel.get("iri")[len(PRED):], args))
    return output
def read_rules(data):
    doc = parse(data)
    require(doc.tag == "{" + LRML + "}LegalRuleML", "Wrong LegalRuleML root")
    refs = {x.get("key"): x.get("sameAs") for x in doc.findall("lrml:LegalSources/lrml:LegalSource", NS)}
    require(refs == {"src100-3": "article-100.akn.xml#" + SOURCE_3,
                     "src100-4": "article-100.akn.xml#" + SOURCE_4}, "Wrong source link")
    links = {}
    for link in doc.findall("lrml:Associations/lrml:Association", NS):
        s = link.find("lrml:appliesSource", NS)
        require(s is not None and s.get("keyref", "").lstrip("#") in refs, "Dangling source")
        for t in link.findall("lrml:toTarget", NS):
            k = t.get("keyref", "").lstrip("#")
            require(k not in links, "Duplicate rule link")
            links[k] = refs[s.get("keyref").lstrip("#")].split("#")[1]
    result = {}
    for x in doc.find("lrml:Statements", NS):
        ident = x.get("key")
        require(ident in links and ident not in result, "Invalid statement ID")
        r = x.find("ruleml:Rule", NS)
        require(r is not None and r.get("closure") == "universal", "Wrong rule closure")
        conditions = read_atoms(r.find("ruleml:if/ruleml:And", NS))
        then = r.find("ruleml:then", NS)
        obligation = then.find("lrml:Obligation", NS)
        conclusion = read_atoms(obligation if obligation is not None else then)
        require(len(conclusion) == 1, "Unsupported conclusion")
        typ = x.tag.split("}")[-1]
        result[ident] = (typ, links[ident], conditions, conclusion[0], obligation is not None)
    expected = {
        "art100-default-quorum": ("ConstitutiveStatement", SOURCE_3,
            [("default-applies", ("M",)), ("attendance-at-least-one-tenth", ("M",))], ("quorum", ("M",)), False),
        "art100-default-no-quorum": ("ConstitutiveStatement", SOURCE_3,
            [("default-applies", ("M",)), ("attendance-below-one-tenth", ("M",))], ("no-quorum", ("M",)), False),
        "art100-meeting-duty": ("PrescriptiveStatement", SOURCE_4,
            [("meeting-in-progress", ("M",)), ("presides-over", ("P", "M")), ("no-quorum", ("M",))],
            ("adjourn-or-suspend-until-quorum", ("P", "M")), True)
    }
    require(result == expected and set(links) == set(expected), "Wrong conditions, conclusion or clause")
    return result
def load():
    a = (DEMO / "article-100.akn.xml").read_bytes()
    require(hashlib.sha256(a).hexdigest() == AKN_HASH, "The exact, independently checked text has changed")
    root = parse(a)
    refs = root.findall(".//akn:subsection", NS)
    require([(r.get("eId"), r.find("akn:num", NS).text) for r in refs] ==
            [(SOURCE_3, "(3)"), (SOURCE_4, "(4)")], "Wrong Akoma Ntoso clauses")
    a_link = root.find(".//akn:original", NS).get("href")
    require(a_link == "https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=75", "Wrong source page")
    raw = (DEMO / "article-100.lrml.xml").read_bytes()
    rules = read_rules(raw)
    cases = json.loads((DEMO / "cases.json").read_text())
    labels = ["54 present", "55 present", "Rule not confirmed"]
    require([(c["basis"], c["counts"]) for c in cases] ==
            [("default", [543, 54]), ("default", [543, 55]), ("unknown", [543, 54])], "Unexpected demo cases")
    for x in cases:
        require(x["meeting"] == x["presider"] == "yes", "Demo assumes a known sitting and presider")
        total, present = x["counts"]
        facts = {("meeting-in-progress", ("M",)), ("presides-over", ("P", "M"))}
        if x["basis"] == "default":
            facts.add(("default-applies", ("M",)))
        context = "attendance-at-least-one-tenth" if 10 * present >= total else "attendance-below-one-tenth"
        facts.add((context, ("M",)))
        seen = []
        for ident, (_, _, conditions, conclusion, _) in rules.items():
            if all(p in facts for p in conditions):
                facts.add(conclusion)
                seen.append(ident)
        quorum = ("quorum" if ("quorum", ("M",)) in facts else
                  "noQuorum" if ("no-quorum", ("M",)) in facts else "unresolved")
        duty = ("adjournOrSuspendUntilQuorum" if ("adjourn-or-suspend-until-quorum", ("P", "M")) in facts else
                "noQuorumBasedDuty" if quorum == "quorum" else "unresolved")
        require((seen, quorum, duty) == (x["xml"], x["quorum"], x["duty"]), "XML case outcome mismatch")
    snippets = []
    for text, file in [("Akoma Ntoso source", "article-100.akn.xml"), ("LegalRuleML rules", "article-100.lrml.xml"), ("Lean checks", "Quorum.lean")]:
        snippets.append({"name": text, "file": file, "text": (DEMO / file).read_text()})
    return {"cases": cases, "labels": labels, "source": a_link, "snippets": snippets}
def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    a = p.parse_args()
    d = load()
    xml = (DEMO / "article-100.lrml.xml").read_bytes()
    for before, after in [(b"src100-3", b"false-source"), (b"no-quorum", b"quorum"),
                          (b"presides-over", b"person-present")]:
        bad = xml.replace(before, after, 1)
        require(bad != xml, "Mutation no-op")
        try:
            read_rules(bad)
        except ValueError:
            pass
        else:
            raise ValueError("Unexpected XML mutation accepted")
    code = (DEMO / "Quorum.lean").read_text() + "\nopen PublicQuorumDemo\n"
    for c in d["cases"]:
        basis = ".defaultTextEstablished" if c["basis"] == "default" else ".unresolved"
        total, present = c["counts"]
        f = f"(quorumFinding {basis} (some ({total}, {present})))"
        code += f"example : {f} = .{c['quorum']} := by decide\n"
        code += f"example : quorumDutyFinding .yes .yes {f} = .{c['duty']} := by decide\n"
    with tempfile.TemporaryDirectory() as td:
        proof = Path(td) / "Demo.lean"
        proof.write_text(code, encoding="utf-8")
        subprocess.run([a.lean, "--error=warning", str(proof)], cwd=td, check=True)
    print("Three public examples matched in LegalRuleML replay and Lean; exact text linked and three mutations rejected.")
if __name__ == "__main__":
    main()

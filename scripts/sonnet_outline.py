"""Lean declaration outlines from the Sonnet explorer."""
import re

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|partial|scoped)[ \t]+)*"
    r"(def|abbrev|theorem|lemma|structure|inductive|instance|example)\b[ \t]*(«[^»]+»|[^\s:({\[]+)?"
)

STOP = re.compile(r"^[ \t]*(?:--|/-|@\[|namespace\b|end\b|section\b|open\b|#|set_option\b|example\b|(?:(?:private|protected|noncomputable|partial|scoped)[ \t]+)*(?:def|abbrev|theorem|lemma|structure|inductive|instance|opaque|axiom)\b)")

MARK = re.compile(r"^-- ART ([0-9A-Z]+) \| PDF ([^|]+?) \| (.*)$")

def comment_before(lines, start):
    """The comment sitting directly above a declaration, as one plain line."""
    i = start - 1
    if i >= 0 and lines[i].rstrip().endswith("-/"):
        j = i
        while j >= 0 and "/-" not in lines[j]:
            j -= 1
        block = " ".join(lines[max(j, 0) : i + 1])
        return " ".join(re.sub(r"/-[-!]?|-/", " ", block).split())
    found = []
    while i >= 0 and lines[i].lstrip().startswith("--") and not MARK.match(lines[i]):
        found.append(lines[i].lstrip()[2:].strip())
        i -= 1
    return " ".join(reversed(found))

def outline(code):
    lines = code.split("\n")
    groups = [{"article": None, "pdf": None, "about": "", "line": 1, "decls": []}]
    spaces = []
    in_block = 0
    for i, line in enumerate(lines):
        if mark := MARK.match(line):
            groups.append({"article": mark[1], "pdf": mark[2].strip(), "about": mark[3].strip(), "line": i + 1, "decls": []})
            continue
        was_in_block = in_block
        in_block = max(0, in_block + line.count("/-") - line.count("-/"))
        if was_in_block:
            continue
        if ns := re.match(r"^namespace[ \t]+(\S+)", line):
            spaces.append(ns[1])
            continue
        if end := re.match(r"^end[ \t]+(\S+)", line):
            if spaces and spaces[-1] == end[1]:
                spaces.pop()
            continue
        match = DECL.match(line)
        if not match:
            continue
        kind, name = match[1], match[2]
        if kind == "example":
            name = "example"
        if not name:
            continue
        indent = len(line) - len(line.lstrip())
        stop = i + 1
        while stop < len(lines):
            nxt = lines[stop]
            if STOP.match(nxt) and len(nxt) - len(nxt.lstrip()) <= indent:
                break
            stop += 1
        while stop > i + 1 and not lines[stop - 1].strip():
            stop -= 1
        prefix = ".".join(spaces[1:])  # the first namespace is the module's own
        groups[-1]["decls"].append({
            "name": f"{prefix}.{name}" if prefix and name != "example" else name,
            "kind": {"theorem": "proof", "lemma": "proof", "example": "test", "structure": "type", "inductive": "type"}.get(kind, "rule"),
            "line": i + 1,
            "end": stop,
            "about": comment_before(lines, i),
        })
    return [g for g in groups if g["decls"] or g["article"]]

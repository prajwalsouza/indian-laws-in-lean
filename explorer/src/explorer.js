// The explorer: a floating sidebar, hash routes, search and settings, drawn from the data the build script
// collected from this repository. House style: colour-only selection, no surface inside a surface.

const D = JSON.parse(document.getElementById("data").textContent);
const APP = { name: "Laws in Lean", storeKey: "lawsinlean-public" };
const MODULE = new Map(D.modules.map((m) => [m.id, m]));
const REVIEW = new Map(D.reviews.map((r) => [r.id, r]));
const PART = new Map(D.parts.map((p) => [p.id, p]));
const OMITTED = new Set(D.omitted);
const CONSTITUTION = D.modules.filter((m) => m.area === "constitution");
const LAWS = D.modules.filter((m) => m.area === "law");
const TOOLS = D.modules.filter((m) => m.area === "tool");
const ACT_NAMES = [...new Set(LAWS.map((m) => m.group))].sort((a, b) =>
  LAWS.filter((m) => m.group === b).length - LAWS.filter((m) => m.group === a).length);
const REPO = "https://github.com/prajwalsouza/indian-laws-in-lean";
const OFFICIAL = "https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf";

const $ = (id) => document.getElementById(id);
function el(tag, attrs = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (k === "class") e.className = v;
    else if (k === "html") e.innerHTML = v;
    else if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
    else if (v !== false && v != null) e.setAttribute(k, v === true ? "" : v);
  }
  for (const k of kids.flat(Infinity)) if (k != null && k !== false) e.append(k);
  return e;
}
const store = {
  get(k, d) { try { return localStorage.getItem(`${APP.storeKey}.${k}`) ?? d; } catch { return d; } },
  set(k, v) { try { localStorage.setItem(`${APP.storeKey}.${k}`, v); } catch {} },
};
const reading = { wrap: store.get("wrap", "wrap"), numbers: store.get("numbers", "on"), open: store.get("open", "closed") };
const plural = (n, one, many = one + "s") => `${n} ${n === 1 ? one : many}`;

const look = createLook({ storeKey: APP.storeKey, defaultTheme: "sage", el, icon, redraw });
function redraw() {
  const key = document.activeElement?.dataset?.key;
  render(false);
  if (key) document.querySelector(`[data-key="${CSS.escape(key)}"]`)?.focus({ preventScroll: true });
}

/* ---------- a small, safe Markdown reader: only what the repository's notes use ---------- */
function inline(text) {
  const out = [];
  const re = /\[((?:[^\[\]]|\[[^\]]*\])*)\]\(([^)\s]+)\)|`([^`]+)`|\*\*(.+?)\*\*|(?<![\w*])\*([^*\n]+)\*(?![\w*])/g;
  let last = 0, m;
  while ((m = re.exec(text))) {
    if (m.index > last) out.push(text.slice(last, m.index));
    if (m[1] != null) {
      const url = m[2];
      if (url.startsWith("#/")) out.push(el("a", { href: url }, inline(m[1])));
      else if (url.startsWith("https://")) out.push(el("a", { href: url, target: "_blank", rel: "noreferrer", class: "ext" }, inline(m[1])));
      else out.push(...inline(m[1]));
    } else if (m[3] != null) out.push(el("code", {}, m[3]));
    else if (m[4] != null) out.push(el("strong", {}, inline(m[4])));
    else out.push(el("em", {}, inline(m[5])));
    last = re.lastIndex;
  }
  if (last < text.length) out.push(text.slice(last));
  return out;
}
function markdown(text) {
  const out = [];
  const lines = text.split("\n");
  const cells = (l) => l.trim().replace(/^\||\|$/g, "").split("|").map((c) => c.trim());
  for (let i = 0; i < lines.length; ) {
    const line = lines[i];
    if (!line.trim()) { i++; continue; }
    if (line.startsWith("```")) {
      const body = [];
      for (i++; i < lines.length && !lines[i].startsWith("```"); i++) body.push(lines[i]);
      i++;
      out.push(el("pre", { class: "code plain", tabindex: "0" }, el("code", {}, body.join("\n"))));
    } else if (/^#{1,6} /.test(line)) {
      out.push(el(line.startsWith("## ") || line.startsWith("# ") ? "h2" : "h3", {}, inline(line.replace(/^#+ /, ""))));
      i++;
    } else if (line.startsWith("|")) {
      const rows = [];
      for (; i < lines.length && lines[i].startsWith("|"); i++) if (!/^\|[\s:|-]+\|?$/.test(lines[i])) rows.push(cells(lines[i]));
      out.push(el("div", { class: "table" }, el("table", {},
        el("thead", {}, el("tr", {}, rows[0].map((c) => el("th", {}, inline(c))))),
        el("tbody", {}, rows.slice(1).map((r) => el("tr", {}, r.map((c) => el("td", {}, inline(c)))))))));
    } else if (/^\s*(?:[-*]|\d+\.) /.test(line)) {
      const ordered = /^\s*\d+\./.test(line);
      const items = [];
      for (; i < lines.length && /^\s*(?:[-*]|\d+\.) |^\s{2,}\S/.test(lines[i]); i++) {
        if (/^\s*(?:[-*]|\d+\.) /.test(lines[i])) items.push(lines[i].replace(/^\s*(?:[-*]|\d+\.) /, ""));
        else items[items.length - 1] += " " + lines[i].trim();
      }
      out.push(el(ordered ? "ol" : "ul", {}, items.map((t) => el("li", {}, inline(t)))));
    } else if (line.startsWith(">")) {
      const body = [];
      for (; i < lines.length && lines[i].startsWith(">"); i++) body.push(lines[i].replace(/^>\s?/, ""));
      out.push(el("blockquote", {}, inline(body.join(" "))));
    } else {
      const body = [];
      for (; i < lines.length && lines[i].trim() && !/^(#{1,6} |\||>|```|\s*(?:[-*]|\d+\.) )/.test(lines[i]); i++) body.push(lines[i].trim());
      out.push(el("p", {}, inline(body.join(" "))));
    }
  }
  return out;
}
const plain = (text) => text.replace(/\[((?:[^\[\]]|\[[^\]]*\])*)\]\([^)]+\)/g, "$1").replace(/[`*]/g, "");

/* ---------- Lean colouring: comments, strings, keywords, numbers ---------- */
const LEAN = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:[^"\\\n]|\\.)*")|\b(def|abbrev|theorem|lemma|structure|inductive|instance|example|namespace|end|import|where|deriving|match|with|if|then|else|let|fun|by|open|section)\b|\b(\d+)\b/g;
function colour(code) {
  const parts = [];
  let last = 0, m;
  LEAN.lastIndex = 0;
  while ((m = LEAN.exec(code))) {
    if (m.index > last) parts.push(["", code.slice(last, m.index)]);
    parts.push([m[1] ? "c" : m[2] ? "s" : m[3] ? "k" : "n", m[0]]);
    last = LEAN.lastIndex;
  }
  if (last < code.length) parts.push(["", code.slice(last)]);
  const lines = [[]];
  for (const [cls, text] of parts) text.split("\n").forEach((piece, i) => {
    if (i) lines.push([]);
    if (piece) lines.at(-1).push(cls ? el("span", { class: cls }, piece) : document.createTextNode(piece));
  });
  return lines;
}
const fileLines = new Map();
function codeBlock(m, from, to) {
  if (!fileLines.has(m.id)) fileLines.set(m.id, colour(m.code));
  const lines = fileLines.get(m.id).slice(from - 1, to);
  return el("pre", { class: "code" + (reading.wrap === "wrap" ? " wrap" : "") + (reading.numbers === "on" ? " numbered" : ""), tabindex: "0", "aria-label": `Lean, lines ${from} to ${to}` },
    el("code", {}, lines.map((nodes, i) => el("span", { class: "ln", "data-n": from + i }, nodes.map((n) => n.cloneNode(true)), "\n"))));
}
async function copy(text, button) {
  try { await navigator.clipboard.writeText(text); button.textContent = "Copied"; }
  catch { button.textContent = "Select the code to copy it"; }
  setTimeout(() => (button.textContent = "Copy"), 1800);
}

/* ---------- shared pieces ---------- */
const linkIcon = (name, label, href, external) =>
  el("a", { class: "act", href, target: external ? "_blank" : null, rel: external ? "noreferrer" : null },
    el("span", { class: "ic", html: icon(name) }), el("span", { class: "t" }, label));
const head = (title, lede) => [el("h1", {}, el("span", { class: "t" }, title)), lede ? el("p", { class: "lede" }, lede) : null];
const articleLabel = (m) => !m.articles.length ? "" : (m.articles.length > 1 ? "Articles " : "Article ") + m.range;
function moduleRow(m) {
  return el("li", {}, el("a", { href: `#/m/${m.id}`, class: "item" },
    el("span", { class: "tag" }, m.area === "constitution" ? m.range : ""),
    el("span", { class: "body" }, el("b", {}, m.title), m.outline[0]?.guide?.title ? el("small", {}, m.outline[0].guide.title) : null)));
}

/* ---------- pages ---------- */
function overview() {
  const finding = D.findings[0];
  const figure = (n, label, href) => el("a", { href, class: "figure" }, el("b", {}, String(n)), el("span", {}, label));
  const covered = new Map(CONSTITUTION.flatMap((m) => m.articles.map((a) => [a, m])));
  return [
    head("Indian laws, checked in Lean", "We take a small piece of law and write it as a rule a computer can check. Follow each example back to the official text, even if you have never used Lean."),
    el("div", { class: "home-start" },
      el("button", { type: "button", class: "act", onclick: openSearch },
        el("span", { class: "ic", html: icon("magnifying-glass") }), "Search the explorer"),
      el("span", {}, "Try ", SEARCH_EXAMPLES.map((example, i) => [
        i ? " · " : "", el("button", { type: "button", onclick: () => openSearch(example) }, example)]))),
    el("div", { class: "figures" },
      figure(D.totals.publicLabels, "Constitution articles covered in part", "#/constitution/map"),
      figure(D.totals.actSections, "section of the Right to Education Act", "#/laws"),
      figure(D.modules.length, "Lean files whose checks passed", "#/progress")),
    el("a", { class: "strip", href: "#/constitution/map", "aria-label": `Article map: ${D.totals.publicLabels} article labels in the public edition` },
      D.parts.flatMap((p) => p.articles).map((a) => el("i", { class: covered.has(a) ? "has" : "" }))),
    finding ? el("section", {},
      el("h2", {}, finding.title),
      el("p", { class: "prose" }, inline(finding.checked)),
      el("p", { class: "status" }, inline(finding.status))) : null,
    el("p", { class: "note" }, "Work in progress, not legal advice. A passing Lean check shows the code follows the rules we wrote down, not that we read the law correctly."),
  ];
}

function checkedFormatCatalogue(selected) {
  const entries = D.checkedFormats || [];
  const item = entries.find((x) => x.id === selected);
  const base = REPO + "/blob/main/examples/checked-formats/";
  const list = (files, pkg, labels) => files.map((name, j) =>
    el("li", {}, linkIcon("link", labels[j] || name, base + pkg + "/" + name, true)));
  if (item) {
    const explain = [
      ["Akoma Ntoso · Read the words", "This file marks the parts we used and links to the official text.", item.akn, item.akn.map((_, i) => item.akn.length > 1 ? "Read source file " + (i + 1) : "Read the source file")],
      ["LegalRuleML · See the rule", "This file describes the facts the rule uses and links its rules to those words.", [item.lrml], ["Open the rules file"]],
      ["Lean · See what we checked", "This is code for the modeled parts. The check tests whether it gives the same answer for the facts we supplied.", [item.lean], ["Open the checked Lean model"]],
    ];
    return [
      el("p", { class: "prose" }, el("a", { href: "#/formats" }, "← All checked examples")),
      head(item.title, item.summary),
      el("p", { class: "status" }, item.comparisons.toLocaleString("en") + " " + (item.metric || "comparisons passed") +
        (item.controls ? " · " + item.controls + " deliberately wrong versions caught" : "")),
      el("section", { class: "format-steps", "aria-label": "Compare the three formats" },
        explain.map(([title, summary, files, labels], i) => el("div", { class: "format-step" },
          el("h2", {}, (i + 1) + ". " + title), el("p", { class: "prose" }, summary),
          el("ul", { class: "list" }, list(files, item.id, labels))))),
      el("h2", {}, "Read the official pages"),
      el("p", { class: "prose" }, item.pages.map((p) => linkIcon("link", "PDF page " + p, D.constitutionPdf + "#page=" + p, true))),
      el("h2", {}, "What we did not check"),
      el("p", { class: "note" }, item.limits),
    ];
  }
  const tally = new Set(entries.flatMap((x) => x.articles)).size;
  const results = el("ul", { class: "list", id: "checked-format-results" });
  const resultCount = el("p", { class: "status", "aria-live": "polite" });
  const input = el("input", { id: "checked-format-search", type: "search", placeholder: "Try 56 or President", autocomplete: "off", "aria-controls": "checked-format-results" });
  function filter() {
    const query = input.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
    const matches = entries.filter((x) => {
      const field = (x.title + " " + x.summary + " " + x.articles.join(" ")).toLowerCase();
      return query.every((q) => field.includes(q));
    });
    resultCount.textContent = matches.length === 0 ? "No matching examples." :
      matches.length + (matches.length === 1 ? " matching example" : " matching examples");
    results.replaceChildren(...matches.map((x) => el("li", {},
      el("div", { class: "format-step" },
        el("h3", {}, el("a", { href: "#/formats/" + x.id }, x.title)),
        el("p", { class: "prose" }, x.summary),
        el("p", { class: "status" }, x.comparisons.toLocaleString("en") + " " + (x.metric || "comparisons passed"))))));
  }
  input.addEventListener("input", filter);
  filter();
  return [
    head("Constitution in three formats", "Read the official words, see how we wrote down the rule, and look at the check. We model only the listed parts, not whole articles by default."),
    el("p", { class: "prose" }, el("a", { href: "#/formats/54" }, "Try the interactive Article 100 example: is 54 enough to hold a vote?")),
    el("p", { class: "status" }, tally + " article labels in the checked library below."),
    el("label", { for: "checked-format-search" }, "Find a checked example"), input, resultCount, results,
    el("p", { class: "note" }, "These checks use examples we made up. They don't decide real cases or settle disagreements about what the law means."),
  ];
}

function threeFormats(selected) {
  if (!["54", "55", "unknown"].includes(selected)) return checkedFormatCatalogue(selected);
  const d = D.threeFormats;
  const keys = ["54", "55", "unknown"];
  const i = keys.includes(selected) ? keys.indexOf(selected) : 0;
  const f = d.cases[i];
  const titles = ["Akoma Ntoso · the words", "LegalRuleML · the rule", "Lean · the check"];
  const explanations = [
    "This file tags the two clauses, keeps their words as printed, and points you to the official page.",
    "This file says which facts a rule needs and what follows. It links each rule to the exact clause above.",
    "This file checks the count and what follows from the supplied facts. If we don't know the applicable rule, it leaves the answer open.",
  ];
  const verdict = {
    noQuorum: ["54 is too few.", "Ten times 54 is 540, less than 543. In this example the sitting has started and the person in the chair is known. The rule says to end the sitting or pause it until enough people are present."],
    quorum: ["55 is enough.", "Ten times 55 is 550, enough to reach 543. This example meets the attendance rule, so it does not trigger a duty to pause under that rule."],
    unresolved: ["We can't tell yet.", "We haven't established that the one-tenth rule applies. The check leaves both the attendance answer and the next step open."],
  }[f.quorum];
  return [
    el("p", { class: "prose" }, el("a", { href: "#/formats" }, "← All checked examples")),
    head("One rule, three formats", "A quorum is the smallest number of people needed for a meeting. Try three examples from Article 100(3)–(4) to see how we go from the words on the page to a result you can check."),
    el("nav", { class: "tabs format-cases", "aria-label": "Choose a prepared example" },
      keys.map((k, j) => el("a", { href: "#/formats/" + k, class: i === j ? "on" : "", "aria-current": i === j ? "page" : null }, d.labels[j]))),
    el("div", { class: "format-answer", "aria-live": "polite" },
      el("h2", {}, verdict[0]), el("p", { class: "prose" }, verdict[1])),
    el("section", { class: "format-steps", "aria-label": "The example in three formats" },
      d.snippets.map((item, j) => el("div", { class: "format-step" },
        el("h2", {}, (j + 1) + ". " + titles[j]),
        el("p", { class: "prose" }, explanations[j]),
        el("details", {}, el("summary", {}, "Show " + item.name),
          el("pre", { class: "code plain", tabindex: "0" }, el("code", {}, item.text)))))),
    el("p", { class: "prose" },
      linkIcon("link", "Read the official page", d.source, true), " · ",
      linkIcon("link", "Get the example files and checks", REPO + "/tree/main/examples/three-formats", true)),
    el("p", { class: "note" }, "This demo uses three made-up sets of facts and shows results checked ahead of time. It does not run Lean in your browser or tell you what happened in a real sitting."),
  ];
}

function constitution(view) {
  const map = view === "map";
  const tabs = el("div", { class: "tabs" },
    el("a", { href: "#/constitution", class: map ? "" : "on", "aria-current": map ? null : "page" }, "Models"),
    el("a", { href: "#/constitution/map", class: map ? "on" : "", "aria-current": map ? "page" : null }, "Article map"));
  const top = [head("Constitution", `The public explorer covers parts of ${D.totals.publicLabels} articles. Pick an article to see what we checked and read the official page. This is not the whole Constitution.`), tabs,
    el("p", { class: "prose" }, el("a", { href: "#/formats" }, "Browse the checked articles in all three formats."))];
  if (!map) {
    const used = D.parts.filter((p) => CONSTITUTION.some((m) => m.group === p.id));
    return [...top, used.map((p) => el("section", { id: `part-${p.id}` },
      el("h2", {}, el("span", { class: "eyebrow" }, `Part ${p.id}`), p.name),
      el("ul", { class: "list" }, CONSTITUTION.filter((m) => m.group === p.id).map(moduleRow)))),
      TOOLS.length ? el("section", { id: "part-tools" }, el("h2", {}, "How the checking works"), el("ul", { class: "list" }, TOOLS.map(moduleRow))) : null];
  }
  const covered = new Map(CONSTITUTION.flatMap((m) => m.articles.map((a) => [a, m])));
  const formatPages = new Map((D.checkedFormats || []).flatMap((f) => f.articles.map((a) => [a, f])));
  return [...top,
    el("p", { class: "legend" }, el("span", { class: "has" }, "Has a model"), el("span", {}, "Not yet"), el("span", { class: "gone" }, "Omitted from the text")),
    D.parts.map((p) => el("section", { class: "mappart", id: `part-${p.id}` },
      el("h2", {}, el("span", { class: "eyebrow" }, `Part ${p.id}`), p.name),
      el("div", { class: "map" }, p.articles.map((a) => {
        const m = covered.get(a);
        const f = formatPages.get(a);
        if (f) return el("a", { href: `#/formats/${f.id}`, class: "has", title: `Article ${a}: ${f.title}`, "aria-label": `Article ${a}: three checked formats` }, a);
        return m ? el("a", { href: `#/m/${m.id}`, class: "has", title: `Article ${a}: ${m.title}`, "aria-label": `Article ${a}: ${m.title}` }, a)
          : el("span", { class: OMITTED.has(a) ? "gone" : "", title: OMITTED.has(a) ? `Article ${a}: omitted` : `Article ${a}: no model yet` }, a);
      }))))];
}

function laws() {
  return [
    head("Other laws", "This public release models section 4 of the Right to Education Act, not the entire Act."),
    ACT_NAMES.map((name) => el("section", { id: `act-${slugOf(name)}` },
      el("h2", {}, name),
      el("ul", { class: "list laws" }, LAWS.filter((m) => m.group === name).map(moduleRow)))),
  ];
}
const slugOf = (s) => s.toLowerCase().replace(/[^a-z0-9]+/g, "-");

function modulePage(m, line) {
  const back = m.area === "law" ? ["Other laws", "#/laws"] : ["Constitution", "#/constitution"];
  const where = m.area === "constitution" ? `Part ${m.group} · ${articleLabel(m)}` : m.area === "law" ? m.group : "Tool";
  const count = (kind) => m.outline.reduce((n, g) => n + g.decls.filter((d) => d.kind === kind).length, 0);
  const view = line === "file" ? "file" : "rules";
  const focus = Number(line) || 0;
  const reviews = m.reviews.map((id) => REVIEW.get(id)).filter(Boolean);
  return [
    el("p", { class: "crumb" }, el("a", { href: back[1] }, back[0]), el("span", {}, where)),
    el("h1", {}, el("span", { class: "t" }, m.title)),
    el("p", { class: "lede" }, "Start with the question in plain English. Open a rule below to read the code, or follow its link to the official text."),
    m.summary ? el("p", { class: "status" }, "We checked these parts against the official text and tested the code in Lean. This is not a review for every legal use.") : null,
    m.indexed || m.area === "tool" ? null : el("p", { class: "status" }, "Not listed in the repository’s index tables, so its review status is not recorded here."),
    m.open ? el("p", { class: "prose" }, el("strong", {}, "Still open. "), inline(m.open)) : null,
    el("div", { class: "sources" },
      m.pages ? el("span", { class: "pages" }, "Official text, PDF page ", inline(m.pages)) : null,
      linkIcon("link", "File on GitHub", `${REPO}/blob/main/${m.file}`, true),
      reviews.map((r) => linkIcon("list-check", reviews.length > 1 ? r.title : "Review note", `#/reviews/${r.id}`))),
    m.references?.length ? el("details", {}, el("summary", {}, "Additional official sources"),
      el("ul", {}, m.references.map((r) => el("li", {}, el("a", {href:r.url, target:"_blank", rel:"noreferrer"}, r.title), " · ", r.role)))) : null,
    el("div", { class: "codehead" },
      el("h2", {}, "In the code"),
      el("div", { class: "tabs" },
        el("a", { href: `#/m/${m.id}`, class: view === "rules" ? "on" : "" }, "Rule by rule"),
        el("a", { href: `#/m/${m.id}/file`, class: view === "file" ? "on" : "" }, "Whole file"))),
    el("p", { class: "counts" }, [plural(count("rule"), "rule"), plural(count("type"), "type"), plural(count("proof") + count("test"), "proof or test", "proofs and tests")].join(" · ")),
    view === "file" ? codeBlock(m, 1, m.code.split("\n").length) : ruleGroups(m, focus),
  ];
}
// The articles come first; the helpers they share are listed after them.
function ruleGroups(m, focus) {
  const all = m.outline.map((g, i) => [g, i]);
  const articles = all.filter(([g]) => g.article);
  const shared = all.filter(([g]) => !g.article);
  return [
    articles.map(([g, i]) => group(m, g, i, focus)),
    shared.map(([g, i]) => group(m, g, i, focus, articles.length ? "Shared building blocks" : "")),
  ];
}
function group(m, g, i, focus, label) {
  return el("div", { class: "group", id: `g-${i}` },
    label ? el("div", { class: "grouphead" }, el("h3", {}, label)) : null,
    g.article ? el("div", { class: "grouphead" },
      el("div", { class: "rule-intro" }, el("h3", {}, el("span", { class: "eyebrow" }, g.heading), g.guide.title),
        el("p", { class: "plain-rule" }, g.guide.explain)),
      el("div", { class: "sources" }, (g.sources || []).map((p) => linkIcon("link", p.label, p.url, true)))) : null,
    g.article ? el("details", { class: "scope-note" }, el("summary", {}, "What we checked, in detail"), el("p", {}, g.about)) : null,
    g.decls.map((d) => declaration(m, d, focus)));
}
function declaration(m, d, focus) {
  const box = el("details", { class: "decl", id: `L${d.line}` },
    el("summary", {},
      el("span", { class: "chev", html: icon("chevron-right") }),
      el("span", { class: "body" }, el("code", {}, d.name), d.about ? el("small", {}, d.about) : null),
      el("span", { class: `kind ${d.kind}` }, d.kind)));
  const fill = () => {
    if (box.querySelector(".code")) return;
    const button = el("button", { type: "button", class: "copy", onclick: () => copy(m.code.split("\n").slice(d.line - 1, d.end).join("\n"), button) }, "Copy");
    box.append(codeBlock(m, d.line, d.end), button);
  };
  box.addEventListener("toggle", () => box.open && fill());
  if (reading.open === "open" || focus === d.line) { box.open = true; fill(); }
  return box;
}

function findings() {
  return [
    head("Coverage & checks", "What this public edition checks and what it leaves open."),
    el("p", {class:"status"}, `${D.totals.publicLabels} Constitution article labels · ${D.checkedFormats.length} three-format entries · ${D.totals.actSections} Central Act section`),
    el("p", {class:"prose"}, "A source check compares the part we modeled with the official text. A Lean check verifies that the code follows the rules and assumptions we gave it. This page lets you inspect our work. It does not run Lean or tell you what would happen in a real legal case."),
    el("ul", {class:"list"}, D.modules.map(moduleRow)),
    el("p", {class:"note"}, "Not covered here: the remaining articles and clauses, the Schedules, most Acts and a complete timeline of amendments."),
    linkIcon("list-check", "Run the Lean checks yourself", REPO+"#try-it", true),
  ];
}
function reviews() {
  return [
    head("Source notes", "The scope and limitations of each public model."),
    linkIcon("link", "Read the checked source map", REPO+"/blob/main/SOURCES.md", true),
    el("ul", {class:"list"}, D.modules.map(moduleRow)),
    el("ul", { class: "list" }, D.reviews.map((r) => el("li", {}, el("a", { href: `#/reviews/${r.id}`, class: "item" },
      el("span", { class: "tag" }, r.date ? new Date(r.date + "T00:00:00").toLocaleDateString("en-GB", { day: "numeric", month: "short" }) : ""),
      el("span", { class: "body" }, el("b", {}, r.title)))))),
  ];
}
function reviewPage(r) {
  const about = D.modules.filter((m) => m.reviews.includes(r.id));
  return [
    el("p", { class: "crumb" }, el("a", { href: "#/reviews" }, "Review notes"), r.date ? el("span", {}, r.date) : null),
    el("h1", {}, el("span", { class: "t" }, r.title)),
    about.length ? el("div", { class: "sources" }, about.map((m) => linkIcon("book", m.title, `#/m/${m.id}`))) : null,
    el("div", { class: "prose md" }, markdown(r.body)),
  ];
}

/* ---------- settings ---------- */
function readingPage() {
  const set = (key) => (value) => { reading[key] = value; store.set(key, value); redraw(); };
  return [
    el("h2", { html: icon("book") }, el("span", { class: "t" }, "Reading")),
    el("p", { class: "lede" }, "How the Lean code is shown."),
    el("div", { class: "prefs" },
      look.row("Long lines", "Wrap them, or scroll sideways.", look.seg("Long lines", reading.wrap, [["wrap", "Wrap"], ["scroll", "Scroll"]], set("wrap"))),
      look.row("Line numbers", "Numbers match the file in the repository.", look.seg("Line numbers", reading.numbers, [["on", "Show"], ["off", "Hide"]], set("numbers"))),
      look.row("Rules start", "Closed shows the list of names first.", look.seg("Rules start", reading.open, [["closed", "Closed"], ["open", "Open"]], set("open")))),
  ];
}
function aboutPage() {
  const rows = [
    ["What this is", "A reading page for the public Indian Laws in Lean working edition."],
    ["Release scope", "Only the source-mapped models approved for this public release."],
    ["Contents", `${D.modules.length} Lean files · ${D.reviews.length} review notes · ${D.findings.length} findings`],
    ["Official text", el("a", { href: OFFICIAL, target: "_blank", rel: "noreferrer" }, "Constitution, 10 September 2026 edition")],
    ["Rebuild", el("code", {}, "python3 scripts/build_public_sonnet.py")],
    ["Icons", el("a", {href:"https://fontawesome.com/license/free", target:"_blank", rel:"noreferrer"}, "Font Awesome Free 6.5.2 icons · CC BY 4.0")],
    ["Privacy", "No account and no tracking. Settings stay in this browser. Fonts load from Google Fonts."],
  ];
  return [
    el("h2", { html: icon("circle-info") }, el("span", { class: "t" }, "About")),
    el("p", { class: "lede" }, "A passing check means the code follows the rules we wrote down. It cannot tell us whether we read the law correctly, chose the right version or included every exception."),
    el("dl", { class: "about" }, rows.map(([k, v]) => [el("dt", {}, k), el("dd", {}, v)])),
  ];
}
const SETTINGS = [
  { id: "appearance", label: "Appearance", icon: "palette", draw: () => look.appearancePage() },
  { id: "text", label: "Text", icon: "pen", draw: () => look.textPage() },
  { id: "reading", label: "Reading", icon: "book", draw: readingPage },
  { id: "about", label: "About", icon: "circle-info", draw: aboutPage },
];
function settings(pageId) {
  const page = SETTINGS.find((p) => p.id === pageId) ?? SETTINGS[0];
  return el("div", { class: "set" },
    el("h1", {}, el("span", { class: "t" }, "Settings")),
    el("nav", { class: "sub", "aria-label": "Settings pages" },
      SETTINGS.map((p) => el("a", { href: `#/settings/${p.id}`, class: p === page ? "on" : "", "aria-current": p === page ? "page" : null },
        el("span", { class: "ic", html: icon(p.icon) }), el("span", { class: "label" }, p.label)))),
    el("section", { class: "page" }, page.draw()));
}

/* ---------- sidebar: sections, then the contents of the page you are on ---------- */
const NAV = [
  { route: "/", label: "Overview", icon: "house" },
  { route: "/constitution", label: "Constitution", icon: "book" },
  { route: "/laws", label: "Other laws", icon: "scale-balanced" },
  { route: "/formats", label: "Three formats", icon: "link" },
  { route: "/progress", label: "Coverage & checks", icon: "list-check" },
  { route: "/reviews", label: "Source notes", icon: "link" },
];
function drawSide(section) {
  $("nav").replaceChildren(
    el("button", { type: "button", id: "searchbtn", title: "Search ( / )", "aria-label": "Search", onclick: openSearch },
      el("span", { class: "ic", html: icon("magnifying-glass") }), el("span", { class: "label" }, "Search"), el("kbd", { class: "label" }, "/")),
    ...NAV.map((n) => el("a", { href: `#${n.route}`, class: section === n.route ? "on" : "", "aria-current": section === n.route ? "page" : null, title: n.label },
      el("span", { class: "ic", html: icon(n.icon) }), el("span", { class: "label" }, n.label))));
  const s = $("settings");
  const on = section === "/settings";
  s.className = on ? "on" : "";
  s.title = "Settings";
  s.setAttribute("aria-label", "Settings");
  s.innerHTML = `<span class="ic">${icon("gear")}</span><span class="label">Settings</span>`;
}
// Contents entries scroll the page; they never change the address, so Back still leaves the page.
function drawContents(title, entries) {
  $("contents").replaceChildren(...(entries.length < 2 ? [] : [
    el("p", { class: "label" }, title),
    ...entries.map(([label, id, hint]) => el("button", { type: "button", "data-target": id, onclick: () => {
      document.getElementById(id)?.scrollIntoView({ behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "auto" : "smooth", block: "start" });
      setDrawer(false);
    } }, hint ? el("span", { class: "hint label" }, hint) : null, el("span", { class: "label" }, label))),
  ]));
  spy();
}
function spy() {
  const buttons = [...$("contents").querySelectorAll("button")];
  if (!buttons.length) return;
  let current = buttons[0];
  for (const b of buttons) {
    const target = document.getElementById(b.dataset.target);
    if (target && target.getBoundingClientRect().top < innerHeight * 0.3) current = b;
  }
  for (const b of buttons) b.classList.toggle("on", b === current);
}

/* ---------- search: rank pointers to the material actually in this edition ---------- */
const SEARCH_EXAMPLES = ["Article 100", "casting vote", "late school admission"];
const STOP_WORDS = new Set("a about according after again am an and any are as at be been being by can could did do does for from had has have how i in into is it many me must my need of on or our please really s shall should so somebody someone tell that the their there these they this to up was were what when where which who why will with would you your".split(" "));
const WORDS = {
  voting: "vote", votes: "vote", voted: "vote", tied: "tie", ties: "tie", broken: "break", breaking: "break",
  mps: "mp", members: "member", people: "member", persons: "person", attending: "present", attendance: "present",
  costs: "cost", expenses: "cost", states: "state", children: "child", classes: "class", schools: "school",
  enrolling: "admission", enrolment: "admission", enrollment: "admission", enroll: "admission", enrol: "admission",
  admitted: "admission", admits: "admission", lawfully: "lawful", offenses: "offence", offense: "offence",
  proceedings: "proceeding", convicted: "conviction", imprison: "imprisonment", appointments: "appointment",
  seats: "seat", vacant: "vacancy", vacate: "vacancy", empty: "vacancy", left: "leave", leaves: "leave",
  citations: "citation", notifications: "notification", notices: "notice",
};
const normal = (text) => text.normalize("NFKC").replace(/([a-z0-9])([A-Z])/g, "$1 $2")
  .toLowerCase().replace(/[^a-z0-9]+/g, " ").trim();
const terms = (text) => normal(text).split(" ").filter((word) => word && !STOP_WORDS.has(word))
  .map((word) => WORDS[word] || word);
const compact = (text) => text.trim().toLowerCase();
const INDEX = [
  ...(D.checkedFormats || []).map((x) => ({
    type: "three checked formats", title: x.title, description: x.summary,
    sub: "Words, rules and Lean checks", href: `#/formats/${x.id}`,
    fields: [x.title, x.summary, x.limits], refs: x.articles.map((a) => `article:${a}`),
    kind: "rule", priority: 12,
  })),
  ...D.modules.flatMap((m) => m.outline.filter((g) => g.article).map((g) => ({
    type: "rule from the source", title: g.heading, description: g.guide.title,
    sub: m.area === "law" ? "Right to Education Act" : m.title,
    href: `#/m/${m.id}/${g.line}`, fields: [g.guide.title, g.guide.keywords, g.guide.explain, g.about],
    refs: m.area === "constitution" ? g.article.split("–").map((label) => `article:${label.toUpperCase()}`) :
      [`section:${g.article.match(/\d+[A-Z]*/i)?.[0].toUpperCase()}`],
    kind: "rule", priority: 12,
  }))),
  ...D.modules.map((m) => ({
    type: "model", title: m.title, sub: m.area === "constitution" ? articleLabel(m) : "Right to Education Act",
    href: `#/m/${m.id}`, fields: [m.title, m.group, m.range, m.file], priority: 4, kind: "model",
  })),
  ...D.modules.flatMap((m) => m.outline.flatMap((g) => g.decls.filter((d) => d.kind !== "test").map((d) => ({
    type: "name in the code", title: d.name, sub: g.heading || m.title, href: `#/m/${m.id}/${d.line}`,
    fields: [d.name, d.about], mono: true, priority: 0, kind: "code",
  })))),
  ...D.modules.flatMap((m) => m.references.map((r) => ({
    type: "related source", title: r.title, sub: m.title, fields: [r.title, r.role],
    href: `#/m/${m.id}`, priority: 0, kind: "source",
  }))),
];
for (const item of INDEX) {
  item.primary = new Set(terms(item.title + " " + (item.description || "")));
  item.words = new Set(terms(item.fields.join(" ")));
  item.phrases = item.fields.map((word) => terms(word).join(" "));
}
function references(query) {
  const clean = query.trim().replace(/\./g, "").toLowerCase();
  const bare = clean.match(/^(\d{1,3}[a-z]{0,2})$/);
  if (bare) return [`article:${bare[1].toUpperCase()}`];
  return Array.from(clean.matchAll(/\b(articles?|art|sections?|sec)\s*(\d{1,3}(?:[a-z]{1,2}|\s*-\s*[a-z]{1,2})?)\b/g),
    ([, kind, value]) => `${kind.startsWith("s") ? "section" : "article"}:${value.replace(/[^0-9a-z]/g, "").toUpperCase()}`);
}
function find(query) {
  const q = compact(query);
  if (!q) return [];
  const refs = references(q);
  const tokens = [...new Set(terms(q))].slice(0, 30);
  const phrase = terms(q).join(" ");
  const hits = [];
  for (const item of INDEX) {
    if (refs.length) {
      if (item.refs?.some((v) => refs.includes(v))) hits.push({ item, score: 1000 });
      continue;
    }
    const exact = q === compact(item.title);
    const matches = tokens.filter((token) => item.words.has(token));
    const last = tokens.at(-1);
    const prefix = last?.length >= 3 && !item.words.has(last) &&
      [...item.words].some((word) => word.startsWith(last));
    if (!exact && (!tokens.length || matches.length + (prefix ? 1 : 0) < Math.ceil(tokens.length * 2 / 3))) continue;
    // An exact Lean name wins; otherwise a source-mapped rule outranks equally close helper code.
    const all = matches.length === tokens.length;
    const inTitle = matches.filter((token) => item.primary.has(token)).length;
    const hasPhrase = phrase && item.phrases.some((text) => ` ${text} `.includes(` ${phrase} `));
    const score = (exact ? 200 : 0) + (all ? 24 : 0) + (hasPhrase ? 14 : 0) + 10 * matches.length +
      2 * inTitle + item.priority + (prefix ? 1 : 0);
    hits.push({ item, score });
  }
  hits.sort((a, b) => b.score - a.score || a.item.title.localeCompare(b.item.title, "en"));
  return hits.slice(0, 12).map((hit) => hit.item);
}
function openSearch(initial = "") {
  if (document.querySelector(".search")) return;
  const previous = document.activeElement;
  const wasDrawer = phone.matches && document.body.classList.contains("drawer");
  setDrawer(false);
  const input = el("input", { type: "search", placeholder: "Article, topic, or name in the code", "aria-label": "Search the public explorer", "aria-describedby": "search-hint", autocomplete: "off", spellcheck: "false" });
  const resultStatus = el("p", { class: "search-status", role: "status", "aria-atomic": "true" });
  const examples = el("div", { class: "search-examples" }, "Try ",
    SEARCH_EXAMPLES.map((example) => el("button", {type:"button", onclick: () => { input.value = example; update(); input.focus(); }}, example)));
  const results = el("div", { class: "results" });
  const dialog = el("dialog", { class: "search", "aria-label": "Search" },
    el("div", { class: "field" }, el("span", { class: "ic", html: icon("magnifying-glass") }), input,
      el("button", { type: "button", class: "icob", "aria-label": "Close search", onclick: () => dialog.close(), html: icon("circle-xmark") })),
    el("p", { id: "search-hint", class: "search-hint" }, "Find rules, official sources and code included here. This does not answer new legal questions."),
    examples, resultStatus, results);
  let links = [], at = 0, navigating = false;
  const mark = () => links.forEach((a, i) => { a.classList.toggle("on", i === at); if (i === at) a.scrollIntoView({ block: "nearest" }); });
  const update = () => {
    const found = find(input.value);
    const active = Boolean(input.value.trim());
    examples.hidden = active;
    links = [];
    at = 0;
    results.replaceChildren(...found.map((item) => {
      const a = el("a", { href: item.href, onclick: () => {
        navigating = item.href !== location.hash;
        dialog.close();
      } },
        el("span", { class: "hit" }, el("span", { class: item.mono ? "mono" : "" }, item.title),
          item.description ? el("span", { class: "hit-desc" }, item.description) : null),
        el("small", {}, item.sub, el("span", { class: "hit-type" }, item.type)));
      links.push(a);
      return a;
    }));
    resultStatus.textContent = !active ? "" : found.length ? plural(found.length, "match") :
      "No match in this public edition. The rule may be outside what we cover. Try a topic or an article number.";
    if (found.length) mark();
  };
  input.addEventListener("input", update);
  input.addEventListener("keydown", (e) => {
    if ((e.key === "ArrowDown" || e.key === "ArrowUp") && links.length) {
      e.preventDefault();
      at = Math.max(0, Math.min(links.length - 1, at + (e.key === "ArrowDown" ? 1 : -1)));
      mark();
    } else if (e.key === "Enter" && !e.isComposing && links.length) { e.preventDefault(); links[at]?.click(); }
    else if (e.key === "Escape") { e.preventDefault(); dialog.close(); }
  });
  dialog.addEventListener("click", (e) => { if (e.target === dialog) dialog.close(); });
  dialog.addEventListener("close", () => {
    dialog.remove();
    if (!navigating) {
      if (wasDrawer) $("menu").focus({preventScroll:true});
      else previous?.focus({preventScroll:true});
    }
  });
  document.body.append(dialog);
  dialog.showModal();
  input.focus();
  if (typeof initial === "string" && initial) { input.value = initial; update(); }
}

/* ---------- sidebar open/shut, and the drawer on phones ---------- */
function setShut(shut) {
  document.body.classList.toggle("shut", shut);
  store.set("side", shut ? "shut" : "open");
  const t = $("tog");
  t.innerHTML = icon(shut ? "angles-right" : "angles-left");
  t.title = shut ? "Open the sidebar ( [ )" : "Collapse the sidebar ( [ )";
  t.setAttribute("aria-label", t.title);
  t.setAttribute("aria-expanded", String(!shut));
}
const phone = matchMedia("(max-width: 760px)");
function setDrawer(open) {
  document.body.classList.toggle("drawer", open);
  $("menu").setAttribute("aria-expanded", String(open));
  $("side").inert = phone.matches && !open;
  $("main").inert = phone.matches && open;
}

/* ---------- routing ---------- */
function render(moved = true) {
  let parts;
  try { parts = decodeURIComponent(location.hash.replace(/^#\/?/, "")).split("/").filter(Boolean); }
  catch { parts = []; }
  let [first, second, third] = parts;
  if (first === "articles") first = second ? "m" : "constitution";
  if (first === "evidence") {
    second ||= "parliament";
    if (MODULE.has(second)) {
      third = Object.hasOwn(D.oldEvidenceRoutes[second] || {}, third) ? D.oldEvidenceRoutes[second][third] :
          (second === "parliament" && !parts[1] ? D.oldEvidenceRoutes.parliament["100"] : undefined);
      first = "m";
    } else first = "constitution";
  }
  let body, section = "/", title = "", contents = ["", []];
  if (first === "constitution") {
    section = "/constitution"; title = "Constitution";
    body = constitution(second);
    contents = ["Parts", D.parts.filter((p) => second === "map" || CONSTITUTION.some((m) => m.group === p.id)).map((p) => [p.name, `part-${p.id}`, p.id])];
  } else if (first === "laws") {
    section = "/laws"; title = "Other laws";
    body = laws();
    contents = ["Acts", ACT_NAMES.map((n) => [n.replace(/, \d{4}$/, ""), `act-${slugOf(n)}`])];
  } else if (first === "m" && MODULE.has(second)) {
    const m = MODULE.get(second);
    section = m.area === "law" ? "/laws" : "/constitution"; title = m.title;
    body = modulePage(m, third);
    const marked = m.outline.map((g, i) => [g, i]).filter(([g]) => g.article);
    if (third !== "file") contents = ["In this file", marked.map(([g, i]) => [g.guide.title, `g-${i}`, g.article])];
  } else if (first === "formats") {
    section = "/formats"; title = "Constitution in three formats";
    body = threeFormats(second);
  } else if (first === "findings" || first === "progress") {
    section = "/progress"; title = "Coverage & checks";
    body = findings();
  } else if (first === "reviews") {
    section = "/reviews";
    const r = REVIEW.get(second);
    title = r ? r.title : "Review notes";
    body = r ? reviewPage(r) : reviews();
  } else if (first === "settings") {
    section = "/settings"; title = "Settings";
    body = settings(second);
  } else body = overview();

  drawSide(section);
  const main = $("main");
  main.className = section === "/settings" ? "" : "doc";
  main.replaceChildren(...[body].flat(Infinity).filter(Boolean));
  drawContents(...contents);
  document.title = title ? `${title} · ${APP.name}` : APP.name;
  if (moved) {
    setDrawer(false);
    const target = first === "m" && Number(third) ? document.getElementById(`L${third}`) : null;
    if (target) { target.scrollIntoView({ block: "center" }); target.querySelector("summary").focus({ preventScroll: true }); }
    else { scrollTo(0, 0); $("main").focus({ preventScroll: true }); }
  }
}

addEventListener("hashchange", () => { if (location.hash !== "#main") render(); });
document.querySelector(".skip").addEventListener("click", (e) => { e.preventDefault(); $("main").focus(); });
addEventListener("scroll", () => requestAnimationFrame(spy), { passive: true });
addEventListener("keydown", (e) => {
  const typing = e.target.closest?.("input, textarea, [contenteditable]");
  if ((e.key === "k" && (e.metaKey || e.ctrlKey)) || (e.key === "/" && !typing && !e.metaKey && !e.ctrlKey)) { e.preventDefault(); openSearch(); }
  else if (e.key === "[" && !typing && !e.metaKey && !e.ctrlKey && !phone.matches) setShut(!document.body.classList.contains("shut"));
  else if (e.key === "Escape" && document.body.classList.contains("drawer")) { setDrawer(false); $("menu").focus(); }
});
$("tog").addEventListener("click", () => (phone.matches ? setDrawer(false) : setShut(!document.body.classList.contains("shut"))));
$("menu").addEventListener("click", () => { setDrawer(true); $("tog").focus(); });
$("scrim").addEventListener("click", () => setDrawer(false));
phone.addEventListener("change", () => { setShut(!phone.matches && store.get("side", "open") === "shut"); setDrawer(false); });
setShut(!phone.matches && store.get("side", "open") === "shut");
setDrawer(false);
render();

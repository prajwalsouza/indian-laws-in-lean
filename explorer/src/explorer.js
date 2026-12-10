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
    el("span", { class: "body" }, el("b", {}, m.title), m.summary ? el("small", {}, plain(m.summary)) : null)));
}

/* ---------- pages ---------- */
function overview() {
  const finding = D.findings[0];
  const figure = (n, label, href) => el("a", { href, class: "figure" }, el("b", {}, String(n)), el("span", {}, label));
  const covered = new Map(CONSTITUTION.flatMap((m) => m.articles.map((a) => [a, m])));
  return [
    head("Indian laws, checked in Lean", "Selected rules from Indian law, written as small programs a computer can check, each one linked to the official text."),
    el("div", { class: "figures" },
      figure(D.totals.covered, "article labels in the public models", "#/constitution"),
      figure(D.totals.actSections, "Central Act section in this release", "#/laws"),
      figure(D.modules.length, "Lean modules in the public checks", "#/progress")),
    el("a", { class: "strip", href: "#/constitution/map", "aria-label": `Article map: ${D.totals.covered} article labels in the public edition` },
      D.parts.flatMap((p) => p.articles).map((a) => el("i", { class: covered.has(a) ? "has" : "" }))),
    finding ? el("section", {},
      el("h2", {}, finding.title),
      el("p", { class: "prose" }, inline(finding.checked)),
      el("p", { class: "status" }, inline(finding.status))) : null,
    el("p", { class: "note" }, "Work in progress, not legal advice. A passing Lean check shows the code follows the rules we wrote down, not that we read the law correctly."),
  ];
}

function constitution(view) {
  const map = view === "map";
  const tabs = el("div", { class: "tabs" },
    el("a", { href: "#/constitution", class: map ? "" : "on", "aria-current": map ? null : "page" }, "Models"),
    el("a", { href: "#/constitution/map", class: map ? "on" : "", "aria-current": map ? "page" : null }, "Article map"));
  const top = [head("Constitution", `Selected provisions under ${D.totals.covered} article labels appear in this public release. The map shows only those labels, not the whole Constitution.`), tabs];
  if (!map) {
    const used = D.parts.filter((p) => CONSTITUTION.some((m) => m.group === p.id));
    return [...top, used.map((p) => el("section", { id: `part-${p.id}` },
      el("h2", {}, el("span", { class: "eyebrow" }, `Part ${p.id}`), p.name),
      el("ul", { class: "list" }, CONSTITUTION.filter((m) => m.group === p.id).map(moduleRow)))),
      TOOLS.length ? el("section", { id: "part-tools" }, el("h2", {}, "How the checking works"), el("ul", { class: "list" }, TOOLS.map(moduleRow))) : null];
  }
  const covered = new Map(CONSTITUTION.flatMap((m) => m.articles.map((a) => [a, m])));
  return [...top,
    el("p", { class: "legend" }, el("span", { class: "has" }, "Has a model"), el("span", {}, "Not yet"), el("span", { class: "gone" }, "Omitted from the text")),
    D.parts.map((p) => el("section", { class: "mappart", id: `part-${p.id}` },
      el("h2", {}, el("span", { class: "eyebrow" }, `Part ${p.id}`), p.name),
      el("div", { class: "map" }, p.articles.map((a) => {
        const m = covered.get(a);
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
    m.summary ? el("p", { class: "lede" }, inline(m.summary)) : null,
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
      el("h3", {}, el("span", { class: "eyebrow" }, g.heading), g.about),
      el("div", { class: "sources" }, (g.sources || []).map((p) => linkIcon("link", p.label, p.url, true)))) : null,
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
    el("p", {class:"status"}, `${D.modules.length} Lean modules · ${D.totals.covered} article labels · ${D.totals.actSections} Central Act section`),
    el("p", {class:"prose"}, "Source checks compare the stated scope with the official text. Lean checks the encoded conclusions under their assumptions. This page presents evidence and code; it does not execute Lean or assess an actual legal case."),
    el("ul", {class:"list"}, D.modules.map(moduleRow)),
    el("p", {class:"note"}, "Pending: other articles and clauses, the Schedules, broad Central Acts coverage, and a complete amendment timeline."),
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

/* ---------- search ---------- */
const INDEX = [
  ...D.modules.map((m) => ({ type: "Models", title: m.title, sub: m.area === "constitution" ? articleLabel(m) : m.group, href: `#/m/${m.id}`,
    text: `${m.title} ${m.group} ${m.articles.map((a) => "article " + a).join(" ")} ${plain(m.summary)} ${plain(m.open)}`, articles: m.articles })),
  ...D.findings.map((f) => ({ type: "Findings", title: f.title, sub: "Finding", href: "#/findings", text: `${f.title} ${plain(f.checked)} ${plain(f.status)}` })),
  ...D.reviews.map((r) => ({ type: "Review notes", title: r.title, sub: r.date, href: `#/reviews/${r.id}`, text: `${r.title} ${plain(r.body)}` })),
  ...D.modules.flatMap((m) => m.outline.flatMap((g) => g.decls.filter((d) => d.kind !== "test").map((d) => ({
    type: "Lean names", title: d.name, sub: m.title, href: `#/m/${m.id}/${d.line}`, text: `${d.name} ${d.about}`, mono: true })))),
];
for (const item of INDEX) item.hay = item.text.toLowerCase();
function find(query) {
  const q = query.trim().toLowerCase();
  if (!q) return [];
  const article = q.match(/^(?:art(?:icle|\.)?\s*)?(\d+[a-z]{0,2})$/)?.[1]?.toUpperCase();
  const terms = q.split(/\s+/);
  const hits = [];
  for (const item of INDEX) {
    const exact = article && item.articles?.includes(article);
    if (!exact && !terms.every((t) => item.hay.includes(t))) continue;
    const title = item.title.toLowerCase();
    hits.push([exact ? 0 : title.startsWith(q) ? 1 : title.includes(q) ? 2 : 3, item]);
  }
  const order = ["Models", "Findings", "Review notes", "Lean names"];
  const best = hits.sort((a, b) => a[0] - b[0]).map((h) => h[1]);
  return order.flatMap((type) => best.filter((i) => i.type === type).slice(0, type === "Lean names" ? 12 : 8));
}
function openSearch() {
  if (document.querySelector(".search")) return;
  setDrawer(false);
  const input = el("input", { type: "search", placeholder: "Article 100, casting vote, GST…", "aria-label": "Search", autocomplete: "off", spellcheck: "false" });
  const results = el("div", { class: "results", "aria-live": "polite" });
  const dialog = el("dialog", { class: "search", "aria-label": "Search" },
    el("div", { class: "field" }, el("span", { class: "ic", html: icon("magnifying-glass") }), input,
      el("button", { type: "button", class: "icob", "aria-label": "Close search", onclick: () => dialog.close(), html: icon("circle-xmark") })),
    results);
  let links = [], at = 0;
  const mark = () => links.forEach((a, i) => { a.classList.toggle("on", i === at); if (i === at) a.scrollIntoView({ block: "nearest" }); });
  input.addEventListener("input", () => {
    const found = find(input.value);
    let type = "";
    links = [];
    at = 0;
    results.replaceChildren(...found.flatMap((item) => {
      const a = el("a", { href: item.href, onclick: () => dialog.close() },
        el("span", { class: item.mono ? "mono" : "" }, item.title), el("small", {}, item.sub));
      links.push(a);
      const heading = item.type !== type ? el("p", { class: "eyebrow" }, item.type) : null;
      type = item.type;
      return [heading, a].filter(Boolean);
    }));
    if (!found.length && input.value.trim()) results.append(el("p", { class: "none" }, "No matches. Try an article number or a shorter word."));
    mark();
  });
  input.addEventListener("keydown", (e) => {
    if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      e.preventDefault();
      at = Math.max(0, Math.min(links.length - 1, at + (e.key === "ArrowDown" ? 1 : -1)));
      mark();
    } else if (e.key === "Enter" && !e.isComposing) { e.preventDefault(); links[at]?.click(); }
    else if (e.key === "Escape") { e.preventDefault(); dialog.close(); }
  });
  dialog.addEventListener("click", (e) => { if (e.target === dialog) dialog.close(); });
  dialog.addEventListener("close", () => dialog.remove());
  document.body.append(dialog);
  dialog.showModal();
  input.focus();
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
    if (third !== "file") contents = ["In this file", marked.map(([g, i]) => [g.about.split(/[;.]/)[0], `g-${i}`, g.article])];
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
    else scrollTo(0, 0);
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

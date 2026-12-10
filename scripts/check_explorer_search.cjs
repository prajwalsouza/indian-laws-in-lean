/* Exercise the exact search code bundled into the offline public viewer. No npm dependencies. */
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");

const html = fs.readFileSync(path.join(__dirname, "../docs/index.html"), "utf8");
const data = JSON.parse(html.match(/<script type="application\/json" id="data">([^]*?)<\/script>/)[1]);
const script = html.slice(html.indexOf("/* ---------- search: rank pointers"), html.indexOf("function openSearch(initial"));
const search = vm.runInNewContext(`
const articleLabel = m => m.articles.join(", ");
${script}
find;`, { D: data });

const first = (q) => search(q)[0];
assert.equal(first("Article 100")?.title, "Article 100");
assert.equal(first("Art.21-A")?.title, "Article 21A");
assert.equal(first("21")?.title, "Article 21");
assert.equal(first("79")?.title, "Articles 79–80");
assert.equal(first("how many MPs need to be present to vote?")?.title, "Article 100");
assert.equal(first("Who breaks a tied vote?")?.title, "Article 100");
assert.equal(first("late school admission")?.title, "Section 4");
assert.equal(first("Section 4")?.title, "Section 4");
assert.equal(first("checkOrdinaryVote")?.title, "checkOrdinaryVote");
assert.equal(first("quor")?.title, "Article 100");
assert.equal(first("GST")?.title, "Article 269A");
assert.equal(first("can I be tried twice for the same crime?")?.title, "Article 20");
assert.equal(search("Article 366").length, 0);
assert.equal(search("passport renewal fees").length, 0);
assert.equal(search("shrimp aquaculture").length, 0);
assert.equal(search("what is this").length, 0);
assert.equal(search("").length, 0);
assert.equal(data.modules.length, 7);
assert.equal(data.totals.covered, 11);
assert.equal(data.totals.actSections, 1);
console.log("Search checks passed for exact references and Lean names, plain-English questions, and no-match queries.");

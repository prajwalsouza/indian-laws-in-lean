# Which step triggers removal or an election deadline?

Articles 61 and 62. Three signatures out of 13 are fewer than one quarter. An election completed exactly when a scheduled term ends is not before the end. For a casual vacancy, the six-month deadline uses an inclusive last day supplied to the model.

- [`articles-61-62.xml`](articles-61-62.xml) marks the clauses in the official text.
- [`articles-61-62.lrml.xml`](articles-61-62.lrml.xml) links each rule to the matching clause.
- [`Model.lean`](Model.lean) checks what follows from the facts supplied.
- [`source.json`](source.json) records the source pages and exact file hashes.

Both XML files passed their format checks. On 49 invented examples, the rules and Lean agreed on 101 outcomes. Two deliberately wrong versions still fitted the XML schema but failed the Lean checks. Those wrong versions are not part of this download.

**What this does not tell us.** The model needs supplied facts about total membership, which events occurred, the legally relevant calendar, how soon holding an election was possible, and any Article 56 qualification. Whether denial of representation invalidates a removal is left unresolved. There is no independent determination of real events or legal effect. This is not a decision about a real case or a statement that the text is current today. The source is the [Legislative Department’s 10 September 2026 edition](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=60).

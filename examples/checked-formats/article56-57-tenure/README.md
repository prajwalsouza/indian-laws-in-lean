# When does a President’s term end?

Article 56 and Article 57. Can a President still hold office between the end of the term and the successor taking office? Does the text create a two-term limit by itself? This sample keeps a confirmed holdover and an unknown event date separate.

- [`constitution.xml`](constitution.xml) marks the clauses in the official text.
- [`rules.xml`](rules.xml) links each rule to the matching clause.
- [`Model.lean`](Model.lean) checks what follows from the facts supplied.
- [`source.json`](source.json) records the source pages and exact file hashes.

Both XML files passed their format checks. On 54 invented examples, the rules and Lean agreed on 66 outcomes. Two deliberately wrong versions still fitted the XML schema but failed the Lean checks. Those wrong versions are not part of this download.

**What this does not tell us.** Calendar dates, whether a resignation or impeachment took effect, and whether a delay was timely must be supplied. An Article 61 finding is an input here; the two models have not been joined into a test of a real proceeding. This is not a decision about a real case or a statement that the text is current today. The source is the [Legislative Department’s 10 September 2026 edition](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=58).

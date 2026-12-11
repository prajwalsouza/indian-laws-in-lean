# Who qualifies, and what must happen before taking office?

Article 58 and Article 60. Can being a member of the House stand in for being qualified to be elected to it? What changes if the oath is signed at the moment of entry rather than before it?

- [`constitution.xml`](constitution.xml) marks the clauses in the official text.
- [`rules.xml`](rules.xml) links each rule to the matching clause.
- [`Model.lean`](Model.lean) checks what follows from the facts supplied.
- [`source.json`](source.json) records the source pages and exact file hashes.

Both XML files passed their format checks. On 60 invented examples, the rules and Lean agreed on 60 outcomes. Two deliberately wrong versions still fitted the XML schema but failed the Lean checks. Those wrong versions are not part of this download.

**What this does not tell us.** Article 59 is not in this package. The model requires supplied facts about age, citizenship, office of profit, wording, witnesses and order of events. It does not settle competing readings of the prescribed pledge, whether the same witness is required for both acts, or the real effect of a deficient ceremony. This is not a decision about a real case or a statement that the text is current today. The source is the [Legislative Department’s 10 September 2026 edition](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=59).

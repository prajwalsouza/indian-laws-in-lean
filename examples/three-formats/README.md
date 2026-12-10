# One rule, three formats
Try [the demo in the sidebar](https://prajwalsouza.github.io/indian-laws-in-lean/#/formats).

A quorum is the smallest number of people needed for a meeting. Suppose 543
people are members and the one-tenth default applies: 54 is too few; 55 is
enough. If the meeting is already underway and the person in the chair is
known, clause (4) says what to do when too few members are present. If we
don't know which rule applies, the check leaves the answer open.

- `article-100.akn.xml` tags the words and clause IDs in
  [the official Constitution PDF, p. 75](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=75).
- `article-100.lrml.xml` links the conditions and outcomes to those same
  clauses. The example uses a small LegalRuleML profile.
- `Quorum.lean` checks the arithmetic and whether the available facts
  establish a duty. `cases.json` contains the three hypothetical demo cases.

Run `python3 scripts/check_three_formats.py --lean lean` from the repository
root. The check replays the restricted XML rule bridge and asks Lean to
prove the same three results. The browser shows those saved results; it
doesn't run Lean or decide a real sitting. No broader standards conversion
or legal interpretation is certified.

# What can an authorized return change?

Article 7 of the historical citizenship provisions looks at outward migration and a later qualifying return. A complete record can show that no return qualifies. A missing record cannot. And a qualifying return does not, by itself, establish citizenship.

- [`article-7.akn.xml`](article-7.akn.xml) tags the [exclusion](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=35) and [return proviso](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=36) in the Legislative Department’s 10 September 2026 edition.
- [`article-7.lrml.xml`](article-7.lrml.xml) links two conditional rules to those clauses.
- [`Model.lean`](Model.lean) distinguishes a known exclusion, an exception, a case that does not trigger the exclusion, and an unresolved case.
- [`cases.json`](cases.json) and [`source.json`](source.json) list the ten invented cases and exact rule bindings.

Both XML files passed their format checks. The recorded XML replay and actual Lean agreed on all ten cases, including the cut-off date, incomplete histories and a return whose permit authority is unknown. The projection checker rejects the shortcuts “silence proves no return” and “a return permit proves citizenship.”

**What this does not tell us.** A qualifying return removes this particular exclusion and directs the person to the later Article 6(b) route. It does not show that they met that route’s other requirements, establish historical facts, grant citizenship, or determine anyone’s status now.

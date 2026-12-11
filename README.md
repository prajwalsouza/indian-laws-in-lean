# Indian Laws in Lean

[**Open the Evidence Explorer**](https://prajwalsouza.github.io/indian-laws-in-lean/) · [Browse Constitution in three formats](https://prajwalsouza.github.io/indian-laws-in-lean/#/formats) · [See what we checked](https://prajwalsouza.github.io/indian-laws-in-lean/#/progress)

**A work in progress, not legal advice.** This public edition covers parts of the Constitution and one section of the Right to Education Act. The [live coverage view](https://prajwalsouza.github.io/indian-laws-in-lean/#/progress) and the [three-format index](https://prajwalsouza.github.io/indian-laws-in-lean/#/formats) show what is available. It does not cover the whole Constitution or all Indian laws.

## What are we doing?

We take a small piece of law and write down the rule, the facts it needs and the result it gives. We write that in **Lean**, a programming language that can also check whether a result follows from the rules we wrote. Each example links back to a page in the official text so you can see what our code is based on.

**Try it:** Search for [Article 100](https://prajwalsouza.github.io/indian-laws-in-lean/#/evidence/parliament/100) or type “how many MPs need to be present to vote?” In the example, 54 out of 543 members is not enough to hold an ordinary vote under the default attendance rule. 55 is enough to meet that rule. A tied vote is a separate question: if the presiding officer has not cast the deciding vote, the model says one is needed. This is not a model of how a bill passes through both Houses.

**One rule, three formats.** Pick **Three formats** in the sidebar. For each entry, you can read the words on the official page (Akoma Ntoso), see the conditions we read from them (LegalRuleML), and see the code that checks the answer for the facts we give it (Lean). Every entry says what was checked and what was left out. Try [the Article 100 example](https://prajwalsouza.github.io/indian-laws-in-lean/#/formats/54) with 54 members, 55, or a case where we don’t know which rule applies. [Get the checked files](examples/checked-formats/README.md).

You can also search by a section, a phrase like “late school admission” or a name used in the code. Results point to material already in the explorer. The site does not read a new legal case or run Lean in your browser.

## Where to start

| Question | Open the source and model |
| --- | --- |
| Who makes up Parliament? How do routine votes work? | [Parliament and ordinary voting](SOURCES.md#parliament) |
| If someone becomes President at noon, was their old seat empty that morning? | [When a seat becomes vacant](SOURCES.md#uncertain-time) |
| What protections exist in criminal cases, and what about life, liberty and education? | [Convictions, liberty and education](SOURCES.md#convictions-education) |
| Which magistrates does a given official notice cover? | [Magistrates notification](SOURCES.md#magistrates) |
| Who collects GST between States? How much is left after collection costs? | [Inter-State GST](SOURCES.md#gst) and [net proceeds](SOURCES.md#net-proceeds) |
| Can a child start school after missing earlier classes? | [Right to Education Act, section 4](SOURCES.md#education-act) |

The [source map](SOURCES.md) shows exactly which official pages go with each rule. There is also a [JSON copy](sources.json) for other tools. For offline reading, download [the standalone HTML file](docs/index.html) and open it in your browser. The official links still need an internet connection.

## What a check does and does not tell you

A **source check** compares the part we modeled with the official text. A **Lean check** verifies that the code follows the rules and assumptions we gave it. Neither tells us we picked the only right reading, included every exception or know the facts of a real case. The other articles, Schedules, most Acts and a complete amendment timeline are outside this release.

Take [Article 59](https://prajwalsouza.github.io/indian-laws-in-lean/#/evidence/uncertain-time/59). Suppose the President took office at noon. If the time of taking office is the cutoff, the old seat was not vacant at 9 a.m. If the entire date counts, it was. These are two readings we model to show the difference, not two court rulings. The [Lean example](models/Uncertainty.lean) leaves them separate. If the evidence does not settle a fact, the code does not pretend to know it.

## Try it

Want to run the checks yourself? Install [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and run:

```sh
bash scripts/check.sh
```

The models use Lean’s built-in libraries. The checks verify package links and compile the released models. They do not replay every recorded comparison. To rebuild the HTML after changing the public models, source map or explorer, run `python3 scripts/build_explorer.py`. Add `--check` to test that the HTML matches those inputs.

## Other work

- [Leanvidhan](https://github.com/Kuberwastaken/leanvidhan) reconstructs amendments and checks historical references. We [link to its results for comparison](SOURCES.md#cross-checks-and-independent-work) without importing its code or data.
- [TraceCite](https://github.com/prajwalsouza/TraceCite) is a separate tool for connecting claims to the passages behind them.

No open-source reuse license has been selected for this starter. Linked sources and related projects have their own terms.

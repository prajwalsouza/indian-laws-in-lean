# Indian Laws in Lean

**Work in progress.** A small, source-linked research prototype. It is not a complete formalization of the Constitution or of Indian law, and it is not legal advice.

[**Open the live Evidence Explorer**](https://prajwalsouza.github.io/indian-laws-in-lean/) · [Public coverage and checks](https://prajwalsouza.github.io/indian-laws-in-lean/#/progress)

**Checked so far:** seven Lean modules cover selected parts of **11 Constitution articles and one Central Act section**. **Still pending in this public edition:** the remaining articles and clauses, the Schedules, broad Central Acts coverage, and a complete timeline of amendments. A passing build is not the same as a complete or legally validated model.

Can we show what follows from a provision **without silently filling in missing facts**? These Lean models separate what the text says, what must be supplied as evidence, and which conclusions follow from those inputs.

For example, with 543 members and 54 present, the default quorum is not met. With 55 present, one aye and no noes can carry an ordinary question. A tied vote with no recorded casting vote is a different result: **a casting vote is required**. The example is not a model of passing legislation through both Houses.

The explorer has **Constitution**, **Other laws**, **Coverage & checks**, and **Source notes** views. Browse a model rule by rule or open the whole Lean file. Follow each rule back to the official PDF. For offline use, download [the standalone HTML](docs/index.html) and open it in a browser. Source links still require internet access. To run the formal checks yourself, see [Try it](#try-it).

## What’s here

| Example | What it shows |
| --- | --- |
| [Parliament and ordinary voting](SOURCES.md#parliament) | Distinguishes bad inputs, attendance, a tied vote and an alternate voting rule. |
| [Uncertain vacancy time](SOURCES.md#uncertain-time) | Shows whether the facts, the reading, or both can change the answer. |
| [Convictions, liberty and education](SOURCES.md#convictions-education) | Models the stated protections and leaves external case facts explicit. |
| [Magistrates notification](SOURCES.md#magistrates) | Checks a class, date and exception against one supplied instrument. |
| [Inter-State GST](SOURCES.md#gst) and [net proceeds](SOURCES.md#net-proceeds) | Separates classification, collection, apportionment, certification and fund treatment. |
| [Right to Education Act, section 4](SOURCES.md#education-act) | Models one admission rule, not the whole Act. |

The [human-readable source map](SOURCES.md) connects each example to the relevant official passage and explains what the check does **not** establish. The same mapping is in [machine-readable form](sources.json). The examples are synthetic. A successful Lean run checks the proof relative to the encoded assumptions; it does not decide whether those assumptions hold in real life.

## Try it

With [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) installed, run:

```sh
bash scripts/check.sh
```

The seven models and their shared support code use Lean's bundled libraries and do not require a separate package download.

### When the answer depends on the facts or the reading

In the Article 59 example, ask if the former seat is vacant at 9 a.m. Suppose the only possible times the legislator entered office are 8 a.m. and noon. Under the **entry-instant** reading the answers differ. Under the **entry-date** reading both say vacant. Holding the entry time at noon, the readings disagree. These are illustrative readings, not an interpretation endorsed by a court.

[Lean checks each combination](models/Uncertainty.lean) and [proves that a definite answer agrees with every supplied combination](support/UncertaintyMatrix.lean). If the alternatives cannot be established, the model asks for the missing evidence rather than treating it as false. Agreement over supplied alternatives is not a claim that the law admits only those readings.

After changing a public model or its source map, run `python3 scripts/build_explorer.py` to refresh the explorer. Run `python3 scripts/build_explorer.py --check` to check that the deployed HTML matches the source map and model files.

## Related work

- [Leanvidhan](https://github.com/Kuberwastaken/leanvidhan) independently reconstructs amendments and checks historical references. We link its relevant results in the [source map](SOURCES.md#cross-checks-and-independent-work). No code or datasets are imported.
- [TraceCite](https://github.com/prajwalsouza/TraceCite) is a separate project for linking claims to the passages that support them.

Next: add more case checks after source review and cross-check dated references against independent projects. Preserve disagreements rather than forcing a single answer.

No open-source reuse license has been selected for this starter. Linked sources and related projects have their own terms.

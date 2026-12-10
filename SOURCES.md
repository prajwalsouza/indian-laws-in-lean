# Source map

The primary constitutional source is the [Legislative Department edition dated 10 September 2026](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf). Page locators below are physical PDF pages, not printed folios. A source link supports the stated provision, not every assumption in the model.

<a name="parliament"></a>
## Parliament and ordinary voting

[Lean module](models/Parliament.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [79–80, PDF 67](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=67) | `constitutionOfParliament`, `councilConforms` | Parliament’s components, seat caps and election conditions; not a current member roster. |
| [100, PDF 75](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=75) | `checkOrdinaryVote`, `ordinaryDecision`, `meetingDuty` | Default quorum, ordinary majority and casting vote. A special rule or statute setting another quorum must be established separately. |
| [102, PDF 77](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=77) | `grounds102_1`, `disqualifiedForBeingMember` | Checks specified disqualification grounds from supplied facts. It does not determine a real person’s status. |

<a name="uncertain-time"></a>
## Uncertain vacancy time

[Lean module](models/Uncertainty.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [59, PDF 59](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=59) | `assessThreshold`, `vacantAtEntryInstant`, `vacantOnEntryDate`, `vacancy`, `vacancyAcrossEntryCases` | Entry into office matters. The exact-time and whole-date readings are illustrative, not judicially established. The matrix shows changes attributable to facts and readings separately. |

<a name="convictions-education"></a>
## Convictions, liberty and education

[Lean module](models/CriminalConvictionLifeEducation.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [20, PDF 42](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=42) | `assessConviction`, `repeatBar`, `manikandanBar`, `compelledWitnessBar` | Makes historical law, same-offence evidence and proceeding status explicit. Text-only readings and the court-specific case are separate. |
| [21, PDF 42](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=42) | `deprivationBar` | The applicable procedure and evidence of compliance are inputs. |
| [21A, PDF 42](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=42) | `stateDuty`, `assessEducation` | Distinguishes age evidence and manner of provision; does not determine what an enrolment authority will decide. |

- [P. Manikandan v. CBI, 2024 INSC 1007, paragraphs 31–34](https://api.sci.gov.in/supremecourt/2023/27519/27519_2023_9_1509_58088_Judgement_19-Dec-2024.pdf#page=26): Separate court-specific double-jeopardy example.

<a name="magistrates"></a>
## Scope of a magistrates notification

[Lean module](models/MagistrateNotification.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [237, PDF 141](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=141) | `assess` | A single evidenced notification: class, date, exceptions and modifications. No assumption that any notification exists. |

<a name="gst"></a>
## Inter-State GST and fund exclusions

[Lean module](models/InterstateGoodsServicesTaxApportionment.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [269A, PDF 185–186](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=185) | `inForce`, `levyAndCollection`, `apportionedShare`, `fundExclusion` | Separates classification, levy, apportionment and fund treatment. Import deeming alone does not determine chargeability or place of supply. |

- [101st Constitutional Amendment, section 9](https://www.legislative.gov.in/static/uploads/2025/07/a4250c5ad613af2f4f9347ef45add1db.pdf#page=2): Insertion and commencement context.

- [Union of India v. Mohit Minerals, paragraphs 81–82](https://api.sci.gov.in/supremecourt/2020/23083/23083_2020_4_1501_35969_Judgement_19-May-2022.pdf#page=104): Specific Article 269A recommendation context, not a general claim of binding effect.

<a name="net-proceeds"></a>
## Net proceeds and the CAG’s certificate

[Lean module](models/NetProceedCertificationText.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [279, PDF 190](https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=190) | `netBounds`, `certificateFinality`, `mayProvide` | Amount after collection costs, exact certificate scope, and separately supplied authority for payment rules. Does not decide challenges to a certificate. |

- [Comptroller and Auditor General: constitutional provisions](https://cag.gov.in/en/page-constitutional-provisions): Independent publication of both Article 279 clauses.

<a name="education-act"></a>
## Right to Education Act, section 4

[Lean module](models/RightToEducationSection4.lean)

| Provision and evidence | Lean entry points | Scope and supplied facts |
| --- | --- | --- |
| [Section 4, PDF 5](https://www.indiacode.nic.in/bitstream/123456789/15938/1/the_right_of_children_to_free_and_compulsory_education_act%2C_2009.pdf#page=5) | `ageAppropriateAdmission`, `specialTrainingEntitlement`, `continuationEntitlement` | Models age-appropriate school admission, special training and continuing free education in the scoped case, not the whole Act. |

## Cross-checks and independent work

[Leanvidhan](https://github.com/Kuberwastaken/leanvidhan) independently implements a historical text replay, source-linked readings and reference checks. Its [ordinary-vote model](https://github.com/Kuberwastaken/leanvidhan/blob/68920291a136e9c263d7c3935a6b1aa2b3bddf77/Leanvidhan/Model/Parliament.lean#L15-L24) is a cross-check for the default ordinary majority and quorum under matched assumptions. Its [amendment reference check](https://github.com/Kuberwastaken/leanvidhan/blob/68920291a136e9c263d7c3935a6b1aa2b3bddf77/Leanvidhan/Refs.lean#L378-L380) makes a useful historical comparison for GST commencement. This release neither copies nor imports Leanvidhan code or data. Treat text-replay matches and agreement on modeled legal outcomes as separate claims.

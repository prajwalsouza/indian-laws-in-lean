import Lean

namespace IndianConstitution.FreedomOfReligion

-- Source snapshot supplied for September 10, 2026. PDF numbers are physical pages.
-- Judicial notes and legislative history are separate from the operative model.
-- The supplied excerpts contain no such notes or annotations for these articles.

inductive Uncertainty where
  | evidenceGap (fact : String)
  | authorityDiscretion (authority issue : String)
  deriving DecidableEq, Repr

inductive Finding where
  | yes
  | no
  | unknown (reasons : List Uncertainty)
  deriving DecidableEq, Repr

def Finding.missing (fact : String) : Finding :=
  .unknown [.evidenceGap fact]

-- Supply an authority only where the applicable legal framework gives it discretion.
def Finding.pending (authority issue : String) : Finding :=
  .unknown [.authorityDiscretion authority issue]

def Finding.reasons : Finding → List Uncertainty
  | .unknown reasons => reasons
  | _ => []

def Finding.negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown reasons => .unknown reasons

def Finding.both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, answer | answer, .yes => answer
  | .unknown left, .unknown right => .unknown (left ++ right)

def Finding.either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, answer | answer, .no => answer
  | .unknown left, .unknown right => .unknown (left ++ right)

def Finding.branch (condition whenYes whenNo : Finding) : Finding :=
  match condition with
  | .yes => whenYes
  | .no => whenNo
  | .unknown reasons =>
    match whenYes, whenNo with
    | .yes, .yes => .yes
    | .no, .no => .no
    | _, _ => .unknown (reasons ++ whenYes.reasons ++ whenNo.reasons)

structure ReadingAnswer where
  reading : String
  answer : Finding
  deriving DecidableEq, Repr

inductive ReadingStatus where
  | agreedYes
  | agreedNo
  | unresolved
  | disputed
  deriving DecidableEq, Repr

structure ReadingReport where
  alternatives : List ReadingAnswer
  status : ReadingStatus
  deriving DecidableEq, Repr

-- A yes and a no establish disagreement. An unknown retains its own reasons.
def reportReadings (alternatives : List ReadingAnswer) : ReadingReport :=
  let hasYes := alternatives.any (fun item => decide (item.answer = .yes))
  let hasNo := alternatives.any (fun item => decide (item.answer = .no))
  let hasUnknown := alternatives.any (fun item =>
    match item.answer with
    | .unknown _ => true
    | _ => false)
  let status :=
    if hasYes && hasNo then ReadingStatus.disputed
    else if hasUnknown then ReadingStatus.unresolved
    else if hasYes then ReadingStatus.agreedYes
    else if hasNo then ReadingStatus.agreedNo
    else ReadingStatus.unresolved
  ⟨alternatives, status⟩

-- Bounds are inclusive and use a common scale. Time ordinals order instants.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def Bounds.atMost (bounds : Bounds) (threshold : Nat) (fact : String) : Finding :=
  if bounds.upper ≤ threshold then .yes
  else if threshold < bounds.lower then .no
  else .missing fact

def Bounds.atLeast (bounds : Bounds) (threshold : Nat) (fact : String) : Finding :=
  if threshold ≤ bounds.lower then .yes
  else if bounds.upper < threshold then .no
  else .missing fact

structure PublicConditions where
  publicOrderAllows : Finding
  moralityAllows : Finding
  healthAllows : Finding

def PublicConditions.allow (conditions : PublicConditions) : Finding :=
  (conditions.publicOrderAllows.both conditions.moralityAllows).both
    conditions.healthAllows

inductive PurposeReading where
  | bothRequired
  | eitherSuffices

def PurposeReading.accepts : PurposeReading → Finding → Finding → Finding
  | .bothRequired => Finding.both
  | .eitherSuffices => Finding.either

-- ART 27 | PDF 46 | Compelled tax payment and specific appropriation with tax classification, proceeds linkage, and purpose supplied.
-- Each entry covers one appropriation and its expenses as of the challenged
-- compulsion. Purpose, particular target, and proceeds linkage must coincide.
-- The excerpt supplies no numerical earmarking threshold. Specific appropriation
-- is a legal finding, which can be evaluated under named readings if disputed.

structure Appropriation27 where
  fromTaxProceeds : Finding
  specificallyAppropriatedToExpenses : Finding
  promotion : Finding
  maintenance : Finding
  particularReligion : Finding
  particularDenomination : Finding

def Appropriation27.qualifies (entry : Appropriation27) : Finding :=
  let purpose := entry.promotion.either entry.maintenance
  let target := entry.particularReligion.either entry.particularDenomination
  (entry.fromTaxProceeds.both entry.specificallyAppropriatedToExpenses).both
    (purpose.both target)

structure Payment27 where
  compelled : Finding
  isTax : Finding
  appropriations : List Appropriation27
  recordComplete : Bool

def prohibited27 (payment : Payment27) : Finding :=
  let unlisted :=
    if payment.recordComplete then Finding.no
    else Finding.missing "other appropriations of this tax's proceeds"
  let earmark := payment.appropriations.foldr
    (fun entry answer => entry.qualifies.either answer) unlisted
  (payment.compelled.both payment.isTax).both earmark

private def earmark27 : Appropriation27 :=
  ⟨.yes, .yes, .no, .yes, .no, .yes⟩

example :
    prohibited27 ⟨.yes, .yes, [earmark27], false⟩ = .yes ∧
    prohibited27 ⟨.no, .yes, [earmark27], true⟩ = .no ∧
    prohibited27 ⟨.yes, .no, [earmark27], true⟩ = .no := by decide

example :
    prohibited27 ⟨.yes, .yes,
      [{ earmark27 with particularDenomination := .no },
       { earmark27 with fromTaxProceeds := .no }], true⟩ = .no ∧
    prohibited27 ⟨.yes, .yes, [], false⟩ =
      .missing "other appropriations of this tax's proceeds" := by decide

end IndianConstitution.FreedomOfReligion

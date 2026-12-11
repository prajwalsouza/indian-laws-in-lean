import Lean

namespace IndianConstitution.CriminalConvictionLifeEducation

/-- A finding about a specified fact, legal classification, or rule outcome. -/
inductive Finding where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Finding

def negate : Finding → Finding
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

/-- Keep a definite result only when all possibilities considered agree. -/
def consensus : Finding → Finding → Finding
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

end Finding

/-- Inclusive bounds. A missing interval is represented by `none`. -/
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

namespace Bounds

def point (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

def within (evidence : Option Bounds) (lower upper : Nat) : Finding :=
  match evidence with
  | none => .unknown
  | some b =>
    if lower ≤ b.lower ∧ b.upper ≤ upper then .yes
    else if b.upper < lower ∨ upper < b.lower then .no
    else .unknown

def atLeast (evidence : Option Bounds) (threshold : Nat) : Finding :=
  match evidence with
  | none => .unknown
  | some b =>
    if threshold ≤ b.lower then .yes
    else if b.upper < threshold then .no
    else .unknown

/-- Compare two intervals on a common scale with no additional correlation evidence. -/
def exceeds (actual limit : Bounds) : Finding :=
  if limit.upper < actual.lower then .yes
  else if actual.upper ≤ limit.lower then .no
  else .unknown

/-- Every tick in a supplied interval is a possible event time. Use consecutive
    ticks on the relevant timeline. A change in the answer yields `unknown`. -/
def over (eventTime : Option Bounds) (atTime : Nat → Finding) : Finding :=
  match eventTime with
  | none => .unknown
  | some b =>
    (List.range (b.upper - b.lower)).foldl
      (fun answer offset => answer.consensus (atTime (b.lower + offset + 1)))
      (atTime b.lower)

end Bounds

inductive ReadingStatus where
  | agreedYes
  | agreedNo
  | evidenceUnresolved
  | disputed
  deriving DecidableEq, Repr

structure Alternatives where
  first : Finding
  second : Finding
  deriving DecidableEq, Repr

def Alternatives.status (a : Alternatives) : ReadingStatus :=
  match a.first, a.second with
  | .yes, .yes => .agreedYes
  | .no, .no => .agreedNo
  | .yes, .no | .no, .yes => .disputed
  | _, _ => .evidenceUnresolved

-- ART 20 | PDF 42 | Conviction, punishment, repeated proceedings and compelled testimony. Depends on historical law, offence identity and witness classification.
namespace Art20

-- Judicial notes and history. The supplied page gives no article-specific note
-- or commencement rule. The alternative readings below are textual.

-- Clause (1). The legal input answers whether the charged act violated any
-- law in force when committed. A negative finding covers all applicable law.
/-- A historical penalty limit supplied by the applicable law. Severity is
    measured on a case-specific scale when the penalties can be compared. -/
inductive PenaltyLimit where
  | noPenaltyPermitted
  | maximum (severity : Bounds)
  | unresolved

structure LawAtCommission where
  chargedActViolatedLawInForce : Finding
  penaltyLimit : PenaltyLimit

structure ConvictionCase where
  commissionTime : Option Bounds
  conviction : Finding
  penaltyImposed : Finding
  imposedSeverity : Option Bounds

structure ConvictionAssessment where
  convictionWithoutViolationOfLawInForce : Finding
  excessivePenalty : Finding
  deriving DecidableEq, Repr

def exceedsHistoricalPenalty (imposed : Option Bounds) : PenaltyLimit → Finding
  | .noPenaltyPermitted => .yes
  | .unresolved => .unknown
  | .maximum limit =>
    match imposed with
    | none => .unknown
    | some actual => actual.exceeds limit

def assessConviction (c : ConvictionCase) (lawAt : Nat → LawAtCommission) :
    ConvictionAssessment :=
  { convictionWithoutViolationOfLawInForce :=
      c.conviction.both (Bounds.over c.commissionTime fun t =>
        (lawAt t).chargedActViolatedLawInForce.negate)
    excessivePenalty :=
      c.penaltyImposed.both (Bounds.over c.commissionTime fun t =>
        exceedsHistoricalPenalty c.imposedSeverity (lawAt t).penaltyLimit) }

-- Clause (2). All entries concern the focal person. The case record supplies
-- whether each candidate is an earlier distinct proceeding. The applicable
-- legal classification supplies whether its offence is the same offence.
structure PriorProceeding where
  earlierAndDistinct : Finding
  sameOffence : Finding
  prosecuted : Finding
  punished : Finding

structure RepeatCase where
  prosecuted : Finding
  punished : Finding
  prior : List PriorProceeding
  exhaustivePriorRecord : Bool

def PriorProceeding.qualifies (p : PriorProceeding) : Finding :=
  p.earlierAndDistinct.both (p.sameOffence.both (p.prosecuted.both p.punished))

def RepeatCase.priorQualifyingPair (c : RepeatCase) : Finding :=
  c.prior.foldl (fun found p => found.either p.qualifies)
    (if c.exhaustivePriorRecord then .no else .unknown)

/-- Model comparison of two unranked readings of the printed clause. The
    first looks for a second prosecution-and-punishment pair. The second
    treats the first completed pair as a bar to renewed prosecution. These
    are not statements about which reading courts apply or about other bars. -/
def repeatBar (c : RepeatCase) : Alternatives :=
  let renewed := c.priorQualifyingPair.both c.prosecuted
  ⟨renewed.both c.punished, renewed⟩

/-- A scoped rendering of the application in P. Manikandan v. CBI,
    2024 INSC 1007, paragraphs 31–34. Keep it separate from the
    text-only comparison above. The caller supplies legal classifications;
    this does not decide the legality of all appeals or ordered retrials. -/
structure ManikandanPrior where
  prior : PriorProceeding
  validProsecutionBeforeCompetentJudicialBody : Finding
  priorDispositionInForce : Finding
  sameSetOfFacts : Finding

def ManikandanPrior.qualifies (p : ManikandanPrior) : Finding :=
  p.prior.qualifies.both
    (p.validProsecutionBeforeCompetentJudicialBody.both
      (p.priorDispositionInForce.both p.sameSetOfFacts))

/-- This asks whether the court-backed check bars a fresh proceeding
    seeking prosecution and punishment. It does not require waiting for
    a second sentence to occur. A negative result leaves other bars open.
    A later in-force acquittal may be the disposition after an earlier
    conviction and punishment; an acquittal alone does not supply the
    earlier punishment input. -/
def manikandanBar (prior : ManikandanPrior)
    (freshProceeding seeksProsecutionAndPunishment : Finding) : Finding :=
  prior.qualifies.both (freshProceeding.both seeksProsecutionAndPunishment)

private def inForceAfterPunishment : ManikandanPrior :=
  ⟨⟨.yes, .yes, .yes, .yes⟩, .yes, .yes, .yes⟩

example : manikandanBar inForceAfterPunishment .yes .yes = .yes := rfl
example : manikandanBar inForceAfterPunishment .no .yes = .no := rfl
example : manikandanBar inForceAfterPunishment .yes .no = .no := rfl
example : manikandanBar inForceAfterPunishment .unknown .yes = .unknown := rfl
example : manikandanBar inForceAfterPunishment .yes .unknown = .unknown := rfl

example :
    manikandanBar { inForceAfterPunishment with priorDispositionInForce := .no }
      .yes .yes = .no := rfl
example :
    manikandanBar { inForceAfterPunishment with priorDispositionInForce := .unknown }
      .yes .yes = .unknown := rfl
example :
    manikandanBar { inForceAfterPunishment with sameSetOfFacts := .no }
      .yes .yes = .no := rfl
example :
    manikandanBar { inForceAfterPunishment with
      validProsecutionBeforeCompetentJudicialBody := .no } .yes .yes = .no := rfl
example :
    manikandanBar { inForceAfterPunishment with
      prior := ⟨.yes, .yes, .yes, .no⟩ } .yes .yes = .no := rfl
example :
    manikandanBar { inForceAfterPunishment with
      prior := ⟨.yes, .no, .yes, .yes⟩ } .yes .yes = .no := rfl

-- Clause (3). Accused status is assessed at the time of the demand. Whether
-- the conduct is compelled and amounts to witnessing against oneself is
-- supplied for the same event. The text supplies no classification test.
def compelledWitnessBar (demandTime : Option Bounds) (accusedAt : Nat → Finding)
    (compelled witnessAgainstSelf : Finding) : Finding :=
  (compelled.both witnessAgainstSelf).both (Bounds.over demandTime accusedAt)

private def historicalLaw (t : Nat) : LawAtCommission :=
  ⟨if t < 5 then .no else .yes, .maximum ⟨8, 10, by decide⟩⟩

example :
    assessConviction ⟨some (Bounds.point 4), .yes, .yes, some (Bounds.point 8)⟩
      historicalLaw = ⟨.yes, .no⟩ ∧
    assessConviction ⟨some ⟨4, 5, by decide⟩, .yes, .yes, some (Bounds.point 9)⟩
      historicalLaw = ⟨.unknown, .unknown⟩ ∧
    assessConviction ⟨some (Bounds.point 5), .yes, .yes, some (Bounds.point 11)⟩
      historicalLaw = ⟨.no, .yes⟩ := by decide

private def priorPair : PriorProceeding := ⟨.yes, .yes, .yes, .yes⟩

example :
    repeatBar ⟨.yes, .no, [priorPair], true⟩ = ⟨.no, .yes⟩ ∧
    (repeatBar ⟨.yes, .no, [priorPair], true⟩).status = .disputed ∧
    (repeatBar ⟨.yes, .yes, [priorPair], true⟩).status = .agreedYes ∧
    (repeatBar ⟨.yes, .yes, [⟨.yes, .yes, .yes, .no⟩], true⟩).status =
      .agreedNo ∧
    (repeatBar ⟨.yes, .yes, [], false⟩).status = .evidenceUnresolved := by decide

example :
    compelledWitnessBar (some (Bounds.point 5)) (fun _ => .yes) .yes .yes = .yes ∧
    compelledWitnessBar (some ⟨4, 5, by decide⟩)
      (fun t => if t < 5 then .no else .yes) .yes .yes = .unknown ∧
    compelledWitnessBar none (fun _ => .unknown) .no .yes = .no := by decide

-- Equality with an exact historical maximum does not exceed it, and an
-- unverified actual severity only matters on a known scale with a maximum.
example :
    exceedsHistoricalPenalty (some (Bounds.point 10)) (.maximum (Bounds.point 10)) = .no ∧
    exceedsHistoricalPenalty none .noPenaltyPermitted = .yes ∧
    exceedsHistoricalPenalty none .unresolved = .unknown := by decide

end Art20

end IndianConstitution.CriminalConvictionLifeEducation

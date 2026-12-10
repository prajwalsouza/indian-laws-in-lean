import Lean

/-!
Public WIP: source, scope and limits in SOURCES.md#convictions-education.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=42
-/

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

-- ART 21 | PDF 42 | Deprivation of life or personal liberty. Depends on the governing legal procedure at the deprivation and evidence of compliance.
namespace Art21

-- Judicial notes and history. The supplied page gives no article-specific note
-- or commencement rule.

-- The law input supplies whether the procedure governing this deprivation was
-- established by law at the relevant time. Compliance concerns that procedure.
-- The quoted article does not specify the procedures or their legal criteria.
structure ProcedureFinding where
  establishedByLawAndApplicable : Finding
  followed : Finding

structure DeprivationCase where
  eventTime : Option Bounds
  deprivedOfLife : Finding
  deprivedOfPersonalLiberty : Finding

def deprivationBar (c : DeprivationCase) (procedureAt : Nat → ProcedureFinding) :
    Finding :=
  (c.deprivedOfLife.either c.deprivedOfPersonalLiberty).both
    (Bounds.over c.eventTime fun t =>
      let p := procedureAt t
      (p.establishedByLawAndApplicable.both p.followed).negate)

private def procedure (t : Nat) : ProcedureFinding :=
  ⟨if t < 8 then .no else .yes, .yes⟩

example :
    deprivationBar ⟨some (Bounds.point 7), .no, .yes⟩ procedure = .yes ∧
    deprivationBar ⟨some (Bounds.point 8), .yes, .no⟩ procedure = .no ∧
    deprivationBar ⟨some ⟨7, 8, by decide⟩, .no, .yes⟩ procedure = .unknown ∧
    deprivationBar ⟨some (Bounds.point 8), .no, .yes⟩
      (fun _ => ⟨.yes, .no⟩) = .yes ∧
    deprivationBar ⟨none, .no, .no⟩ (fun _ => ⟨.unknown, .unknown⟩) = .no :=
  by decide

end Art21

-- ART 21A | PDF 42 | State duty to provide free and compulsory education. Depends on age, the upper endpoint reading and the manner determined by State law.
namespace Art21A

-- History. Footnote 2 records insertion by the Constitution (Eighty-sixth
-- Amendment) Act, 2002, s. 2, effective 1 April 2010. No judicial note is supplied.
def effectiveDate : Nat := 20100401

-- Operative scope from this article only. Statutory continuation rights are
-- separate. Evaluate the duty for an individual child. Dates are valid
-- calendar dates encoded as YYYYMMDD. Age is in completed years at the event.
structure ChildAtTime where
  date : Option Bounds
  completedYears : Option Bounds

/-- The first reading includes the entire completed-age year fourteen.
    On the second reading, reaching fourteen ends the covered age range. -/
def stateDuty (child : ChildAtTime) : Alternatives :=
  let inForce := Bounds.atLeast child.date effectiveDate
  ⟨inForce.both (Bounds.within child.completedYears 6 14),
   inForce.both (Bounds.within child.completedYears 6 13)⟩

/-- The manner is entrusted to the State to determine by law. The record
    distinguishes an affirmative finding that no governing manner has been
    prescribed from missing evidence of what the law at the event prescribes. -/
inductive MannerAtTime where
  | leftToStateToDetermineByLaw
  | prescribedByLaw (conforms : Finding)
  | lawUnresolved
  deriving DecidableEq, Repr

structure EducationDelivery where
  -- Provision attributable to the State, not necessarily through a school
  -- it owns or operates directly.
  providedByState : Finding
  free : Finding
  compulsory : Finding
  manner : MannerAtTime

structure EducationAssessment where
  duty : Alternatives
  failureToProvideFreeCompulsoryEducation : Alternatives
  departureFromPrescribedManner : Alternatives
  manner : MannerAtTime
  deriving DecidableEq, Repr

/-- The core duty is assessed independently of the choice of manner. The
    departure finding concerns compliance with a manner already prescribed
    by law. The text gives no particular delivery method or deadline for
    making such a law. -/
def assessEducation (child : ChildAtTime) (delivery : EducationDelivery) :
    EducationAssessment :=
  let duty := stateDuty child
  let coreFailure :=
    (delivery.providedByState.both (delivery.free.both delivery.compulsory)).negate
  let mannerDeparture :=
    match delivery.manner with
    | .leftToStateToDetermineByLaw => Finding.no
    | .prescribedByLaw conforms => conforms.negate
    | .lawUnresolved => .unknown
  { duty := duty
    failureToProvideFreeCompulsoryEducation :=
      ⟨duty.first.both coreFailure, duty.second.both coreFailure⟩
    departureFromPrescribedManner :=
      ⟨duty.first.both mannerDeparture, duty.second.both mannerDeparture⟩
    manner := delivery.manner }

private def onCommencement (age : Nat) : ChildAtTime :=
  ⟨some (Bounds.point effectiveDate), some (Bounds.point age)⟩

example :
    (stateDuty (onCommencement 5)).status = .agreedNo ∧
    (stateDuty (onCommencement 6)).status = .agreedYes ∧
    (stateDuty (onCommencement 13)).status = .agreedYes ∧
    stateDuty (onCommencement 14) = ⟨.yes, .no⟩ ∧
    (stateDuty (onCommencement 14)).status = .disputed ∧
    (stateDuty (onCommencement 15)).status = .agreedNo := by decide

example :
    (stateDuty ⟨some (Bounds.point 20100331), some (Bounds.point 6)⟩).status =
      .agreedNo ∧
    (stateDuty ⟨some ⟨20100331, 20100401, by decide⟩, some (Bounds.point 6)⟩).status =
      .evidenceUnresolved ∧
    stateDuty ⟨some (Bounds.point effectiveDate), some ⟨5, 6, by decide⟩⟩ =
      ⟨.unknown, .unknown⟩ ∧
    stateDuty ⟨some (Bounds.point effectiveDate), some ⟨13, 14, by decide⟩⟩ =
      ⟨.yes, .unknown⟩ := by decide

example :
    assessEducation (onCommencement 6) ⟨.yes, .no, .yes, .leftToStateToDetermineByLaw⟩ =
      ⟨⟨.yes, .yes⟩, ⟨.yes, .yes⟩, ⟨.no, .no⟩, .leftToStateToDetermineByLaw⟩ ∧
    assessEducation (onCommencement 6) ⟨.yes, .yes, .yes, .lawUnresolved⟩ =
      ⟨⟨.yes, .yes⟩, ⟨.no, .no⟩, ⟨.unknown, .unknown⟩, .lawUnresolved⟩ ∧
    (assessEducation (onCommencement 14)
      ⟨.yes, .yes, .yes, .prescribedByLaw .no⟩).departureFromPrescribedManner.status =
        .disputed := by decide

-- A cross-boundary age range is not treated as an established exclusion.
example :
    stateDuty ⟨some (Bounds.point effectiveDate), some ⟨14, 15, by decide⟩⟩ =
      ⟨.unknown, .no⟩ ∧
    (stateDuty ⟨some (Bounds.point effectiveDate), none⟩).status =
      .evidenceUnresolved := by decide

end Art21A

end IndianConstitution.CriminalConvictionLifeEducation

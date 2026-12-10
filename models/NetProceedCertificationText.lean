import Lean

/-!
Public WIP: source, scope and limits in SOURCES.md#net-proceeds.
Primary publication: https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf#page=190
-/

namespace IndianConstitution.NetProceedCertificationText

-- ART 279 | PDF 190 | Net proceeds, CAG ascertainment and certification, and instruments in State-assignment cases. The scope of the cross-references, attribution and assignment facts, and the effect of other express provisions are inputs.

-- Judicial notes and amendment history. The supplied extract gives none
-- specific to Article 279. The definitions below model its operative text.

inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Fact → Fact → Fact
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def observed (value : Bool) : Fact :=
  if value then .yes else .no

-- Absence requires affirmative evidence for the queried case and date.
inductive RecordEvidence (α : Type) where
  | unknown
  | absent
  | present (record : α)

inductive LevyKind where
  | tax
  | duty
  deriving DecidableEq, Repr

structure Levy where
  kind : LevyKind
  identifier : String
  deriving DecidableEq, Repr

inductive LevyCoverage where
  | whole
  | part (identifier : String)
  deriving DecidableEq, Repr

structure AreaSubject where
  levy : Levy
  coverage : LevyCoverage
  area : String
  deriving DecidableEq, Repr

abbrev Day := Nat

-- Dates are ordered day indices on a common scale supplied by the caller.
def occurredBy (asOf : Day) (day : Option Day) : Fact :=
  match day with
  | none => .unknown
  | some day => observed (decide (day ≤ asOf))

-- Clause (1). The definition governs uses in the foregoing provisions of
-- the Chapter. Ascertainment and certification additionally concern a whole
-- levy or an identified part in or attributable to an area.
structure CertificationScope where
  subject : AreaSubject
  forForegoingProvisions : Fact
  inArea : Fact
  attributableToArea : Fact

def certificationApplies (scope : CertificationScope) : Fact :=
  both scope.forForegoingProvisions (either scope.inArea scope.attributableToArea)

structure AmountBounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

structure NetBounds where
  lower : Int
  upper : Int
  ordered : lower ≤ upper

structure NetEvidence where
  proceeds : Option AmountBounds
  collectionCost : Option AmountBounds

-- Bounds must concern the same proceeds in the same monetary unit.
-- Subtracting opposite endpoints encloses all differences inclusively.
-- The resulting enclosure may include values excluded by joint evidence.
-- Signed arithmetic preserves the difference without imposing a zero floor.
def netBounds (proceeds cost : AmountBounds) : NetBounds where
  lower := Int.ofNat proceeds.lower - Int.ofNat cost.upper
  upper := Int.ofNat proceeds.upper - Int.ofNat cost.lower
  ordered := by
    change Int.ofNat proceeds.lower - Int.ofNat cost.upper ≤
      Int.ofNat proceeds.upper - Int.ofNat cost.lower
    have proceedsOrdered : Int.ofNat proceeds.lower ≤ Int.ofNat proceeds.upper :=
      Int.ofNat_le.mpr proceeds.ordered
    have costOrdered : Int.ofNat cost.lower ≤ Int.ofNat cost.upper :=
      Int.ofNat_le.mpr cost.ordered
    omega

def calculatedNet (evidence : NetEvidence) : Option NetBounds :=
  match evidence.proceeds, evidence.collectionCost with
  | some proceeds, some cost => some (netBounds proceeds cost)
  | _, _ => none

inductive DefinitionResult where
  | outsideScope
  | scopeUnresolved
  | evidenceGap
  | calculated (bounds : NetBounds)

-- The definition's scope does not depend on the area's connection to a levy.
def netInForegoingProvisions (forForegoingProvisions : Fact)
    (evidence : NetEvidence) : DefinitionResult :=
  match forForegoingProvisions with
  | .no => .outsideScope
  | .unknown => .scopeUnresolved
  | .yes =>
      match calculatedNet evidence with
      | none => .evidenceGap
      | some bounds => .calculated bounds

-- A caller-supplied query against the evidence. Article 279 sets no threshold.
inductive ThresholdResult where
  | met
  | below
  | straddles
  | evidenceGap
  deriving DecidableEq, Repr

def atLeast (threshold : Int) (bounds : Option NetBounds) : ThresholdResult :=
  match bounds with
  | none => .evidenceGap
  | some bounds =>
      if threshold ≤ bounds.lower then .met
      else if bounds.upper < threshold then .below
      else .straddles

def settledThreshold : ThresholdResult → Option Bool
  | .met => some true
  | .below => some false
  | .straddles | .evidenceGap => none

-- Supply a labelled evidence record for each supported interpretation, such
-- as different classifications of an expense as a cost of collection.
-- Keep each alternative visible, including those with incomplete evidence.
inductive ReadingOutcome (α : Type) where
  | agreed (value : α)
  | unresolved
  | disputed
  deriving DecidableEq, Repr

structure ReadingReport (α β : Type) where
  alternatives : List (String × α)
  outcome : ReadingOutcome β

def reportReadings [DecidableEq β] (settled : α → Option β)
    (alternatives : List (String × α)) : ReadingReport α β :=
  let known := alternatives.filterMap (fun entry => settled entry.2)
  let outcome :=
    match known with
    | [] => .unresolved
    | value :: rest =>
        if rest.any (fun other => decide (other ≠ value)) then .disputed
        else if known.length = alternatives.length then .agreed value
        else .unresolved
  { alternatives := alternatives, outcome := outcome }

-- The net report compares inclusive endpoints. The threshold report marks
-- dispute when supported readings give opposing determinate answers.
def netUnderReadings (readings : List (String × NetEvidence)) :
    ReadingReport (Option NetBounds) (Int × Int) :=
  reportReadings (fun bounds => bounds.map (fun b => (b.lower, b.upper)))
    (readings.map (fun entry => (entry.1, calculatedNet entry.2)))

def thresholdUnderReadings (threshold : Int)
    (readings : List (String × NetEvidence)) :
    ReadingReport ThresholdResult Bool :=
  reportReadings settledThreshold
    (readings.map (fun entry => (entry.1, atLeast threshold (calculatedNet entry.2))))

inductive AuditAuthority where
  | comptrollerAndAuditorGeneralOfIndia
  | other
  deriving DecidableEq, Repr

structure NetAct where
  subject : AreaSubject
  authority : Option AuditAuthority
  day : Option Day

structure NetCertificate where
  act : NetAct
  amount : Option Int

-- A present record is evaluated for the act it identifies. Its failure to
-- qualify conveys nothing about any other act. Article 279 sets no deadline.
def cagActBy (subject : AreaSubject) (asOf : Day) (act : NetAct) : Fact :=
  let authority :=
    match act.authority with
    | none => .unknown
    | some authority => observed (decide (authority = .comptrollerAndAuditorGeneralOfIndia))
  both (observed (decide (act.subject = subject)))
    (both authority (occurredBy asOf act.day))

def ascertainedBy (scope : CertificationScope) (asOf : Day)
    (record : RecordEvidence NetAct) : Fact :=
  match record with
  | .unknown => .unknown
  | .absent => .no
  | .present act => cagActBy scope.subject asOf act

def certifiedBy (scope : CertificationScope) (asOf : Day)
    (record : RecordEvidence NetCertificate) : Fact :=
  match record with
  | .unknown => .unknown
  | .absent => .no
  | .present certificate => cagActBy scope.subject asOf certificate.act

inductive DutyStatus where
  | outsideScope
  | scopeUnresolved
  | applies (ascertainment certification : Fact)
  deriving DecidableEq, Repr

def ascertainmentAndCertification (scope : CertificationScope) (asOf : Day)
    (ascertainment : RecordEvidence NetAct)
    (certificate : RecordEvidence NetCertificate) : DutyStatus :=
  match certificationApplies scope with
  | .no => .outsideScope
  | .unknown => .scopeUnresolved
  | .yes => .applies (ascertainedBy scope asOf ascertainment)
      (certifiedBy scope asOf certificate)

-- Finality attaches to the CAG certificate within this scope. Evidence of a
-- separate ascertainment record and access to the figure are tracked separately.
def certificateFinality (scope : CertificationScope) (asOf : Day)
    (record : RecordEvidence NetCertificate) : Fact :=
  both (certificationApplies scope) (certifiedBy scope asOf record)

def finalCertifiedAmount (scope : CertificationScope) (asOf : Day)
    (record : RecordEvidence NetCertificate) : Option Int :=
  match certificateFinality scope asOf record, record with
  | .yes, .present certificate => certificate.amount
  | _, _ => none

-- Clause (2). The identified levy and State define the assignment case.
-- Actual or possible assignment under this Part is evidence for that case.
-- The power is subject to clause (1) and other express Chapter provisions.
structure AssignmentCase where
  levy : Levy
  state : String
  assignedUnderThisPart : Fact
  mayBeAssignedUnderThisPart : Fact

inductive InstrumentKind where
  | parliamentaryLaw
  | presidentialOrder
  | other
  deriving DecidableEq, Repr

inductive TimeReference where
  | day (value : Day)
  | event (description : String)

inductive PaymentTime where
  | fromTime (reference : TimeReference)
  | atTime (reference : TimeReference)

-- Each matter is evaluated on its own. Several may appear in one instrument.
-- The terms and any event or financial-year identifiers come from the case.
inductive InstrumentMatter where
  | calculationManner (terms : String)
  | paymentTiming (time : PaymentTime)
  | paymentManner (terms : String)
  | financialYearAdjustment (firstYear secondYear : Nat) (terms : String)
  | incidentalOrAncillary (terms : String) (hasNexus : Fact)

def authorizedInstrument : Option InstrumentKind → Fact
  | some .parliamentaryLaw | some .presidentialOrder => .yes
  | some .other => .no
  | none => .unknown

def authorizedMatter : InstrumentMatter → Fact
  | .calculationManner _ | .paymentTiming _ | .paymentManner _ => .yes
  | .financialYearAdjustment firstYear secondYear _ =>
      observed (decide (firstYear ≠ secondYear))
  | .incidentalOrAncillary _ hasNexus => hasNexus

structure InstrumentConstraints where
  respectsClauseOne : Fact
  respectsOtherExpressChapterProvisions : Fact

def mayProvide (assignment : AssignmentCase) (kind : Option InstrumentKind)
    (matter : InstrumentMatter) (constraints : InstrumentConstraints) : Fact :=
  both (either assignment.assignedUnderThisPart assignment.mayBeAssignedUnderThisPart)
    (both (authorizedInstrument kind)
      (both (authorizedMatter matter)
        (both constraints.respectsClauseOne constraints.respectsOtherExpressChapterProvisions)))

-- The instrument's effective period is separate from the payment time it
-- specifies. A known last effective day is inclusive. In an as-of query,
-- assignment and constraint evidence should correspond to the queried case
-- and date.
inductive EffectiveEnd where
  | unknown
  | openEnded
  | throughDay (lastEffectiveDay : Day)

structure EffectivePeriod where
  firstEffectiveDay : Option Day
  last : EffectiveEnd

def inForceOn (period : EffectivePeriod) (day : Day) : Fact :=
  let withinEnd :=
    match period.last with
    | .unknown => .unknown
    | .openEnded => .yes
    | .throughDay lastEffectiveDay => observed (decide (day ≤ lastEffectiveDay))
  both (occurredBy day period.firstEffectiveDay) withinEnd

inductive ProvisionStatus where
  | outsidePower
  | evidenceGap
  | leftToAuthority
  | providedAndInForce
  | providedOutsideEffectivePeriod
  deriving DecidableEq, Repr

-- The exercise record concerns this instrument and matter. When power is
-- established and its exercise is known absent, the choice is discretionary.
def provisionAsOf (assignment : AssignmentCase) (kind : Option InstrumentKind)
    (matter : InstrumentMatter) (constraints : InstrumentConstraints)
    (exercise : RecordEvidence EffectivePeriod) (asOf : Day) : ProvisionStatus :=
  match mayProvide assignment kind matter constraints with
  | .no => .outsidePower
  | .unknown => .evidenceGap
  | .yes =>
      match exercise with
      | .absent => .leftToAuthority
      | .unknown => .evidenceGap
      | .present period =>
          match inForceOn period asOf with
          | .yes => .providedAndInForce
          | .no => .providedOutsideEffectivePeriod
          | .unknown => .evidenceGap

example :
    let bounds := some (netBounds ⟨100, 103, by decide⟩ ⟨8, 10, by decide⟩)
    atLeast 90 bounds = .met ∧ atLeast 95 bounds = .straddles ∧
      settledThreshold (atLeast 95 bounds) = none ∧
      atLeast 96 bounds = .below ∧ atLeast 90 none = .evidenceGap := by
  decide

example :
    let proceeds : AmountBounds := ⟨100, 100, by decide⟩
    let readings : List (String × NetEvidence) :=
      [("expense included", ⟨some proceeds, some ⟨10, 10, by decide⟩⟩),
       ("expense excluded", ⟨some proceeds, some ⟨5, 5, by decide⟩⟩)]
    (netUnderReadings readings).outcome = .disputed ∧
      (thresholdUnderReadings 95 readings).alternatives =
        [("expense included", .below), ("expense excluded", .met)] ∧
      (thresholdUnderReadings 95 readings).outcome = .disputed ∧
      (thresholdUnderReadings 90 readings).outcome = .agreed true ∧
      (thresholdUnderReadings 90
        (("cost evidence missing", ⟨some proceeds, none⟩) :: readings)).outcome =
        .unresolved := by
  decide

example :
    let subject : AreaSubject := ⟨⟨.duty, "D"⟩, .part "P", "A"⟩
    let scope : CertificationScope := ⟨subject, .yes, .unknown, .yes⟩
    let act : NetAct := ⟨subject, some .comptrollerAndAuditorGeneralOfIndia, some 12⟩
    let certificate : RecordEvidence NetCertificate := .present ⟨act, some 95⟩
    certificateFinality scope 11 certificate = .no ∧
      certificateFinality scope 12 certificate = .yes ∧
      certificateFinality { scope with attributableToArea := .no } 12 certificate =
        .unknown ∧
      certificateFinality scope 12
        (.present ⟨{ act with authority := some .other }, some 95⟩) = .no ∧
      certificateFinality scope 12
        (.present ⟨{ act with day := none }, some 95⟩) = .unknown ∧
      ascertainmentAndCertification scope 12 .unknown certificate =
        .applies .unknown .yes ∧
      finalCertifiedAmount scope 12 certificate = some 95 := by
  decide

example :
    let assignment : AssignmentCase := ⟨⟨.tax, "T"⟩, "S", .no, .yes⟩
    let limits : InstrumentConstraints := ⟨.yes, .yes⟩
    let matter := InstrumentMatter.paymentTiming (.atTime (.day 30))
    let period : RecordEvidence EffectivePeriod := .present ⟨some 10, .throughDay 20⟩
    provisionAsOf assignment (some .presidentialOrder) matter limits .absent 10 =
      .leftToAuthority ∧
      provisionAsOf assignment (some .presidentialOrder) matter limits .unknown 10 =
        .evidenceGap ∧
      provisionAsOf assignment (some .presidentialOrder) matter limits period 20 =
        .providedAndInForce ∧
      provisionAsOf assignment (some .presidentialOrder) matter limits period 21 =
        .providedOutsideEffectivePeriod ∧
      mayProvide assignment (some .parliamentaryLaw)
        (.financialYearAdjustment 4 5 "terms") limits = .yes ∧
      mayProvide assignment (some .parliamentaryLaw)
        (.financialYearAdjustment 4 4 "terms") limits = .no ∧
      mayProvide assignment (some .other) matter limits = .no ∧
      mayProvide assignment (some .parliamentaryLaw) matter
        { limits with respectsOtherExpressChapterProvisions := .unknown } = .unknown := by
  decide


-- In-scope text finality does not decide a constitutional challenge.
-- A certificate for a part is not automatically a certificate for the whole.
example :
    let levy : Levy := ⟨.tax, "T"⟩
    let scope : CertificationScope := ⟨⟨levy, .whole, "A"⟩, .yes, .yes, .no⟩
    let partialAct : NetAct := ⟨⟨levy, .part "P", "A"⟩,
      some .comptrollerAndAuditorGeneralOfIndia, some 1⟩
    certificateFinality scope 1 (.present ⟨partialAct, some 8⟩) = .no ∧
      certificateFinality { scope with forForegoingProvisions := .no } 1 .unknown = .no ∧
      ascertainmentAndCertification scope 1 .unknown .absent =
        .applies .unknown .no := by decide

example :
    let assignment : AssignmentCase := ⟨⟨.tax, "T"⟩, "A", .no, .yes⟩
    let timing := InstrumentMatter.paymentTiming (.fromTime (.day 2))
    mayProvide assignment (some .presidentialOrder) timing ⟨.yes, .yes⟩ = .yes ∧
      mayProvide assignment (some .parliamentaryLaw) timing ⟨.no, .yes⟩ = .no ∧
      mayProvide assignment (some .parliamentaryLaw) timing ⟨.yes, .unknown⟩ = .unknown ∧
      mayProvide { assignment with mayBeAssignedUnderThisPart := .no }
        (some .presidentialOrder) timing ⟨.yes, .yes⟩ = .no := by decide

end IndianConstitution.NetProceedCertificationText

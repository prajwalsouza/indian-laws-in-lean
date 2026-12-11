import Lean

namespace IndianConstitution.ArrestDetention

-- ART 22 | PDF 42–44 | Arrest, custody and preventive detention. Case facts, contextual deadlines, parliamentary prescriptions and authority decisions are inputs.

inductive Uncertainty where
  | evidence
  | discretion
  | evidenceAndDiscretion
  deriving DecidableEq, Repr

def Uncertainty.merge (a b : Uncertainty) : Uncertainty :=
  if a = b then a else .evidenceAndDiscretion

inductive Check where
  | yes
  | no
  | unknown (why : Uncertainty)
  deriving DecidableEq, Repr

def Check.neg : Check → Check
  | .yes => .no
  | .no => .yes
  | .unknown why => .unknown why

def Check.both : Check → Check → Check
  | .no, _ | _, .no => .no
  | .yes, b => b
  | a, .yes => a
  | .unknown a, .unknown b => .unknown (a.merge b)

def Check.either (a b : Check) : Check :=
  (a.neg.both b.neg).neg

inductive Finding where
  | satisfied
  | breached
  | pending
  | outsideScope
  | unknown (why : Uncertainty)
  deriving DecidableEq, Repr

def Finding.ofCheck : Check → Finding
  | .yes => .satisfied
  | .no => .breached
  | .unknown why => .unknown why

def Finding.whenApplies : Check → Finding → Finding
  | .yes, f => f
  | .no, _ => .outsideScope
  | .unknown why, .unknown other => .unknown (why.merge other)
  | .unknown why, _ => .unknown why

inductive AuthorityDecision where
  | affirmative
  | negative
  | undecided
  | unverified
  deriving DecidableEq, Repr

def AuthorityDecision.check : AuthorityDecision → Check
  | .affirmative => .yes
  | .negative => .no
  | .undecided => .unknown .discretion
  | .unverified => .unknown .evidence

-- Endpoints are inclusive. Compared times use a common clock and origin.
-- Independent endpoint comparisons can lose precision when variables correlate.
structure Bounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper
  deriving Repr

def Bounds.exact (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

def Bounds.le (a b : Bounds) : Check :=
  if a.upper ≤ b.lower then .yes
  else if b.upper < a.lower then .no
  else .unknown .evidence

def Bounds.lt (a b : Bounds) : Check :=
  if a.upper < b.lower then .yes
  else if b.upper ≤ a.lower then .no
  else .unknown .evidence

def Bounds.minus (a b : Bounds) : Bounds :=
  ⟨a.lower - b.upper, a.upper - b.lower, by
    have ha := a.ordered
    have hb := b.ordered
    omega⟩

def atMost : Option Bounds → Option Bounds → Check
  | some a, some b => a.le b
  | _, _ => .unknown .evidence

def strictlyBefore : Option Bounds → Option Bounds → Check
  | some a, some b => a.lt b
  | _, _ => .unknown .evidence

inductive Event (α : Type) where
  | occurred (data : α)
  | absent
  | unverified

-- Events describe the record through observation. Absence is established
-- through that instant, so absence at an inclusive deadline is a breach.
def timely (observed deadline : Option Bounds) :
    Event (Option Bounds) → Finding
  | .occurred time => .ofCheck (atMost time deadline)
  | .absent =>
    match strictlyBefore observed deadline with
    | .yes => .pending
    | .no => .breached
    | .unknown why => .unknown why
  | .unverified => .unknown .evidence

inductive ReadingAssessment where
  | agreed (finding : Finding)
  | disputed (first second : Finding)
  deriving DecidableEq, Repr

def compareReadings (first second : Finding) : ReadingAssessment :=
  if first = second then .agreed first else .disputed first second

-- Operative clauses (1)–(3). The two exclusions concern only clauses (1)
-- and (2). Enemy-alien status is supplied for the time being assessed.
structure ArrestScope where
  arrested : Check
  detainedInCustody : Check
  enemyAlienAtRelevantTime : Check
  arrestedOrDetainedUnderPreventiveLaw : Check

def ArrestScope.arrestSafeguards (s : ArrestScope) : Check :=
  s.arrested.both
    (s.enemyAlienAtRelevantTime.either s.arrestedOrDetainedUnderPreventiveLaw).neg

def ArrestScope.custodySafeguards (s : ArrestScope) : Check :=
  s.arrestSafeguards.both s.detainedInCustody

-- Clause (1). The grounds deadline applies the contextual promptness
-- standard. Each denial input concerns the person's chosen practitioner.
structure ArrestGrounds where
  observed : Option Bounds
  due : Option Bounds
  informedOfArrestGrounds : Event (Option Bounds)

def arrestGroundsFinding (s : ArrestScope) (g : ArrestGrounds) : Finding :=
  .whenApplies s.custodySafeguards
    (timely g.observed g.due g.informedOfArrestGrounds)

structure ChosenCounsel where
  consultationDenied : Check
  defenseDenied : Check

def consultationFinding (s : ArrestScope) (c : ChosenCounsel) : Finding :=
  .whenApplies s.arrestSafeguards (.ofCheck c.consultationDenied.neg)

def defenseFinding (s : ArrestScope) (c : ChosenCounsel) : Finding :=
  .whenApplies s.arrestSafeguards (.ofCheck c.defenseDenied.neg)

-- Clause (2). Clocks count minutes since arrest and credit necessary travel
-- from the place of arrest to the magistrate's court. The exclusion can be
-- read as credit for travel elapsed at the checkpoint or as an allowance for
-- the whole necessary journey. The alternatives can diverge mid-journey.
inductive JourneyReading where
  | accruedOnly
  | wholeJourney
  deriving DecidableEq, Repr

structure CustodyClock where
  elapsed : Option Bounds
  necessaryJourneyAccrued : Option Bounds
  fullNecessaryJourney : Option Bounds

def CustodyClock.chargeable (c : CustodyClock) (r : JourneyReading) : Option Bounds :=
  let credit := match r with
    | .accruedOnly => c.necessaryJourneyAccrued
    | .wholeJourney => c.fullNecessaryJourney
  match c.elapsed, credit with
  | some elapsed, some journey => some (elapsed.minus journey)
  | some elapsed, none => some ⟨0, elapsed.upper, Nat.zero_le _⟩
  | none, _ => none

def productionLimit : Bounds := .exact (24 * 60)

structure MagistrateTimeline where
  observed : CustodyClock
  -- Identify the first production before the nearest magistrate from the evidence.
  producedBeforeNearest : Event CustodyClock
  -- Latest assessed instant of unauthorized custody through observation or
  -- release. Include earlier gaps and verify coverage of the assessed history.
  latestCustodyWithoutAuthority : Event CustodyClock

def productionFinding (s : ArrestScope) (m : MagistrateTimeline)
    (r : JourneyReading) : Finding :=
  let produced : Event (Option Bounds) := match m.producedBeforeNearest with
    | .occurred clock => .occurred (clock.chargeable r)
    | .absent => .absent
    | .unverified => .unverified
  .whenApplies s.custodySafeguards
    (timely (m.observed.chargeable r) (some productionLimit) produced)

def custodyAuthorityFinding (s : ArrestScope) (m : MagistrateTimeline)
    (r : JourneyReading) : Finding :=
  let acceptable : Check := match m.latestCustodyWithoutAuthority with
    | .occurred clock => atMost (clock.chargeable r) (some productionLimit)
    | .absent => .yes
    | .unverified => .unknown .evidence
  .whenApplies s.custodySafeguards (.ofCheck acceptable)

-- Disputed findings are ordered by accrued credit, then full-journey credit.
def assessJourneyReadings (f : JourneyReading → Finding) : ReadingAssessment :=
  compareReadings (f .accruedOnly) (f .wholeJourney)

end IndianConstitution.ArrestDetention

import Lean

namespace IndianConstitution.PartThreeAuthority

inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

namespace Fact

def both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def either : Fact → Fact → Fact
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

end Fact

-- Inclusive evidence bounds on an ordered scale chosen for the query.
-- Both comparisons decide only when the entire interval comparison agrees.
structure Bounds where
  earliest : Nat
  latest : Nat
  ordered : earliest ≤ latest

def Bounds.exact (n : Nat) : Bounds := ⟨n, n, Nat.le_refl n⟩

def Bounds.atOrBefore (a b : Bounds) : Fact :=
  if a.latest ≤ b.earliest then .yes
  else if b.latest < a.earliest then .no
  else .unknown

def Bounds.before (a b : Bounds) : Fact :=
  if a.latest < b.earliest then .yes
  else if b.latest ≤ a.earliest then .no
  else .unknown

def compareWhenKnown (compare : Bounds → Bounds → Fact) :
    Option Bounds → Option Bounds → Fact
  | some a, some b => compare a b
  | _, _ => .unknown

inductive Legislature where
  | parliament
  | stateLegislature
  | other
  deriving DecidableEq, Repr

structure Law where
  maker : Option Legislature := none
  madeByLaw : Fact := .unknown

def Law.byParliament (law : Law) : Fact :=
  law.madeByLaw.both (match law.maker with
    | some .parliament => .yes
    | some _ => .no
    | none => .unknown)

-- A known decision to leave the power unused differs from a missing record.
-- Coverage is the law's application to the particular person, act, or extent queried.
inductive Exercise where
  | unreported
  | unexercised
  | enacted (law : Law) (inForceAtQuery coversQuery : Fact)

def Exercise.applies (exercise : Exercise) (withinPower : Fact) : Fact :=
  withinPower.both (match exercise with
    | .unreported => .unknown
    | .unexercised => .no
    | .enacted law inForce covers => law.byParliament.both (inForce.both covers))

-- ART 33 | PDF 50 | Parliamentary restriction or abrogation for covered persons; status, purpose, and enacted extent require evidence.
-- Amendment history, PDF 50 note 2. The Fiftieth Amendment substituted this
-- wording effective 11 September 1984. Earlier wording is unavailable here.
-- This version check uses valid calendar days encoded as YYYYMMDD.
def text33Applies (queryDay : Option Bounds) : Fact :=
  compareWhenKnown Bounds.atOrBefore (some (Bounds.exact 19840911)) queryDay

structure Roles33 where
  armedForcesMember : Fact := .unknown
  publicOrderForceMember : Fact := .unknown
  employedInBody : Fact := .unknown
  bodyEstablishedByState : Fact := .unknown
  intelligencePurpose : Fact := .unknown
  counterIntelligencePurpose : Fact := .unknown
  employedInTelecomSystem : Fact := .unknown
  employedInConnectionWithTelecomSystem : Fact := .unknown
  systemSetUpForArmedForce : Fact := .unknown
  systemSetUpForPublicOrderForce : Fact := .unknown
  systemSetUpForQualifyingIntelligenceBody : Fact := .unknown

def Roles33.covered (r : Roles33) : Fact :=
  -- (a) and (b) concern membership. (c) concerns employment in a qualifying body.
  let intelligenceBody := r.employedInBody.both
    (r.bodyEstablishedByState.both (r.intelligencePurpose.either r.counterIntelligencePurpose))
  -- (d) joins employment in or connected with the system to its setup purpose.
  -- The qualifying body in (d) is assessed independently of the person's job in (c).
  let telecomPurpose := r.systemSetUpForArmedForce.either
    (r.systemSetUpForPublicOrderForce.either r.systemSetUpForQualifyingIntelligenceBody)
  let telecomEmployment :=
    r.employedInTelecomSystem.either r.employedInConnectionWithTelecomSystem
  r.armedForcesMember.either
    (r.publicOrderForceMember.either (intelligenceBody.either (telecomEmployment.both telecomPurpose)))

-- The caller supplies the description of a restriction's extent.
inductive Treatment33 (Extent : Type) where
  | restrict (extent : Extent)
  | abrogate

structure Proposal33 (Extent : Type) where
  roles : Roles33
  rightConferredByPartIII : Fact
  properDischargeOfDuties : Fact
  maintenanceOfDiscipline : Fact
  treatment : Treatment33 Extent

def Proposal33.withinPower {Extent : Type} (p : Proposal33 Extent)
    (queryDay : Option Bounds) : Fact :=
  match text33Applies queryDay with
  | .yes => p.roles.covered.both (p.rightConferredByPartIII.both
      (p.properDischargeOfDuties.both p.maintenanceOfDiscipline))
  | _ => .unknown

-- Parliament selects the treatment and its extent by law. The exercise
-- record supplies coverage of that exact treatment at the query time.
def treatmentApplies33 {Extent : Type} (p : Proposal33 Extent)
    (queryDay : Option Bounds) (exercise : Exercise) : Fact :=
  exercise.applies (p.withinPower queryDay)

private def proposal33 : Proposal33 Unit :=
  { roles := { employedInConnectionWithTelecomSystem := .yes
               systemSetUpForPublicOrderForce := .yes }
    rightConferredByPartIII := .yes
    properDischargeOfDuties := .yes
    maintenanceOfDiscipline := .yes
    treatment := .restrict () }

private def parliamentLaw : Law := ⟨some .parliament, .yes⟩
private def stateLaw : Law := ⟨some .stateLegislature, .yes⟩

example : proposal33.withinPower (some (Bounds.exact 19840911)) = .yes ∧
    proposal33.withinPower (some ⟨19840910, 19840911, by decide⟩) = .unknown := by
  decide

example : treatmentApplies33 proposal33 (some (Bounds.exact 19840911))
      (.enacted stateLaw .yes .yes) = .no ∧
    treatmentApplies33 proposal33 (some (Bounds.exact 19840911))
      .unexercised = .no ∧
    treatmentApplies33 proposal33 (some (Bounds.exact 19840911))
      .unreported = .unknown := by
  decide

-- ART 34 | PDF 51 | Indemnity and validation by Parliamentary law; area, martial-law nexus, and timing require evidence.
-- The override extends to the preceding provisions of Part III for an
-- applicable exercise of either power. The supplied page gives no judicial notes.
structure Area34 where
  withinIndia : Fact
  actInSameArea : Fact
  martialLawWasInForce : Fact
  firstActive : Option Bounds := none
  firstInactive : Option Bounds := none

def Area34.qualifies (area : Area34) : Fact :=
  area.withinIndia.both (area.actInSameArea.both area.martialLawWasInForce)

def Area34.activeAt (area : Area34) (actTime : Option Bounds) : Fact :=
  (compareWhenKnown Bounds.atOrBefore area.firstActive actTime).both
    (compareWhenKnown Bounds.before actTime area.firstInactive)

inductive Person34 where
  | unionService
  | stateService
  | other
  deriving DecidableEq, Repr

inductive Validation34 where
  | sentence
  | punishment
  | forfeiture
  | otherAct
  deriving DecidableEq, Repr

inductive Measure34 where
  | indemnify (serviceStatus : Option Person34) (actByPerson orderNexus : Fact)
  | validate (kind : Validation34) (underMartialLaw : Fact)

inductive ReadingStatus where
  | common (finding : Fact)
  | differentWithOpenInput
  | disputed
  deriving DecidableEq, Repr

structure Readings34 where
  qualifyingArea : Fact
  contemporaneous : Fact
  deriving DecidableEq, Repr

def Readings34.status (r : Readings34) : ReadingStatus :=
  match r.qualifyingArea, r.contemporaneous with
  | .unknown, .unknown => .common .unknown
  | .unknown, _ | _, .unknown => .differentWithOpenInput
  | .yes, .yes => .common .yes
  | .no, .no => .common .no
  | _, _ => .disputed

def withinPower34 (area : Area34) (actTime : Option Bounds) :
    Measure34 → Readings34
  | .indemnify _ actByPerson orderNexus =>
      -- All service categories qualify. The nexus covers maintaining or restoring
      -- order. One reading treats prior martial law in the same area as sufficient
      -- for the temporal condition. The heading supports testing contemporaneity.
      -- These are text-and-heading scenarios, not findings about case law.
      let areaReading := area.qualifies.both (actByPerson.both orderNexus)
      ⟨areaReading, areaReading.both (area.activeAt actTime)⟩
  | .validate _ underMartialLaw =>
      -- The supplied legal finding links the particular disposition or act to
      -- martial law. The area and legal nexus are required on both readings.
      let qualifying := area.qualifies.both underMartialLaw
      ⟨qualifying, qualifying⟩

-- Preserve the findings on both readings. An unknown alternative retains
-- its evidentiary meaning even when the readings yield different results.
def measureApplies34 (area : Area34) (actTime : Option Bounds)
    (measure : Measure34) (exercise : Exercise) : Readings34 :=
  let readings := withinPower34 area actTime measure
  ⟨exercise.applies readings.qualifyingArea, exercise.applies readings.contemporaneous⟩

private def area34 : Area34 :=
  { withinIndia := .yes
    actInSameArea := .yes
    martialLawWasInForce := .yes
    firstActive := some (Bounds.exact 10)
    firstInactive := some (Bounds.exact 20) }

private def indemnity34 : Measure34 := .indemnify none .yes .yes

example : withinPower34 area34 (some (Bounds.exact 10)) indemnity34 = ⟨.yes, .yes⟩ ∧
    withinPower34 area34 (some ⟨19, 20, by decide⟩) indemnity34 = ⟨.yes, .unknown⟩ ∧
    (withinPower34 area34 (some ⟨19, 20, by decide⟩) indemnity34).status =
      .differentWithOpenInput ∧
    withinPower34 area34 (some (Bounds.exact 20)) indemnity34 = ⟨.yes, .no⟩ ∧
    (withinPower34 area34 (some (Bounds.exact 20)) indemnity34).status = .disputed := by
  decide

example : measureApplies34 area34 none (.validate .forfeiture .yes)
      (.enacted parliamentLaw .yes .yes) = ⟨.yes, .yes⟩ ∧
    measureApplies34 area34 none (.validate .forfeiture .no)
      (.enacted parliamentLaw .yes .yes) = ⟨.no, .no⟩ := by
  decide

-- ART 35 | PDF 51 | Exclusive legislative power, prompt punishment legislation, and continuation of existing laws; commencement, referenced scope, and Article 372 require inputs.
-- Scope is assessed per provision of a law. The (a)(i) predicates certify
-- the referenced Parliamentary subject matter. The (a)(ii) constructor
-- concerns provisions prescribing punishment for a claimed Part III offence.
-- The supplied page gives no judicial or amendment notes for this article.
inductive Matter35 where
  | article16Clause3 (withinReference : Fact)
  | article32Clause3 (withinReference : Fact)
  | article33 (withinReference : Fact)
  | article34 (withinReference : Fact)
  | punishment (declaredOffenceInPartIII : Fact)
  | other

def Matter35.reserved : Matter35 → Fact
  | .article16Clause3 f | .article32Clause3 f | .article33 f | .article34 f
  | .punishment f => f
  | .other => .no

inductive Power35 where
  | granted
  | excluded
  | outsideScope
  | otherAuthority
  | evidenceGap
  deriving DecidableEq, Repr

-- (a) gives the grant and exclusion priority over contrary constitutional rules.
def legislativePower35 (matter : Matter35) (maker : Option Legislature) : Power35 :=
  match matter.reserved, maker with
  | .no, _ => .outsideScope
  | _, some .other => .otherAuthority
  | .yes, some .parliament => .granted
  | .yes, some .stateLegislature => .excluded
  | _, _ => .evidenceGap

-- The duty concerns each declared offence from commencement. A candidate
-- counts if Parliament made the matching punishment law after commencement
-- and by the query time. Dates here and below are ordered instants.
def punishmentDuty35 (declaredOffence : Fact)
    (commencement query : Option Bounds) : Fact :=
  declaredOffence.both (compareWhenKnown Bounds.atOrBefore commencement query)

structure PunishmentLaw35 where
  law : Law
  coversOffence : Fact
  madeAt : Option Bounds

def PunishmentLaw35.dischargesBy (p : PunishmentLaw35) (declaredOffence : Fact)
    (commencement query : Option Bounds) : Fact :=
  (punishmentDuty35 declaredOffence commencement query).both
    (p.law.byParliament.both (p.coversOffence.both
      ((compareWhenKnown Bounds.before commencement p.madeAt).both
        (compareWhenKnown Bounds.atOrBefore p.madeAt query))))

-- The latest timely instant represents an external assessment of what was
-- practicable. The text gives no fixed period. Bounds are inclusive when
-- supported by evidence, and a missing assessment yields an unknown comparison.
def PunishmentLaw35.timelyBy (p : PunishmentLaw35) (declaredOffence : Fact)
    (commencement query latestTimely : Option Bounds) : Fact :=
  (p.dischargesBy declaredOffence commencement query).both
    (compareWhenKnown Bounds.atOrBefore p.madeAt latestTimely)

def overdueWithoutLaw35 (declaredOffence enactedByQuery : Fact)
    (commencement query latestTimely : Option Bounds) : Fact :=
  (punishmentDuty35 declaredOffence commencement query).both
    (enactedByQuery.negate.both (compareWhenKnown Bounds.before latestTimely query))

inductive ChangeKind35 where
  | alteration
  | repeal
  | amendment
  deriving DecidableEq, Repr

structure Change35 where
  kind : ChangeKind35
  law : Law
  reachesInheritedProvision : Fact
  effectiveAt : Option Bounds

def Change35.endsContinuation (change : Change35) (commencement query : Option Bounds) : Fact :=
  change.law.byParliament.both (change.reachesInheritedProvision.both
    ((compareWhenKnown Bounds.atOrBefore commencement change.effectiveAt).both
      (compareWhenKnown Bounds.atOrBefore change.effectiveAt query)))

structure ChangeRecord35 where
  events : List Change35
  completeThroughQuery : Bool

def ChangeRecord35.endingChange (record : ChangeRecord35)
    (commencement query : Option Bounds) : Fact :=
  record.events.foldl
    (fun found change => found.either (change.endsContinuation commencement query))
    (if record.completeThroughQuery then .no else .unknown)

-- (b) and the Explanation. Article 372 supplies the meaning of "law in force"
-- and the legal status of adaptations and modifications. Inputs report the
-- pre-commencement status in India and the effect of the terms and adaptations
-- on the inherited provision at the query time. An effective Parliamentary
-- change ends this continuation of the affected provision at its effective instant.
structure InheritedLaw35 where
  matter : Matter35
  inForceInIndiaImmediatelyBeforeUnder372 : Fact
  termsPermitAtQuery : Fact
  appliesAfter372AdaptationsAndModifications : Fact

def InheritedLaw35.continues (law : InheritedLaw35) (record : ChangeRecord35)
    (commencement query : Option Bounds) : Fact :=
  let started := compareWhenKnown Bounds.atOrBefore commencement query
  let eligible := law.matter.reserved.both law.inForceInIndiaImmediatelyBeforeUnder372
  let survives := law.termsPermitAtQuery.both law.appliesAfter372AdaptationsAndModifications
  started.both (eligible.both (survives.both (record.endingChange commencement query).negate))

example : legislativePower35 (.article16Clause3 .yes) (some .parliament) = .granted ∧
    legislativePower35 (.punishment .yes) (some .stateLegislature) = .excluded ∧
    legislativePower35 (.article32Clause3 .unknown) (some .stateLegislature) = .evidenceGap ∧
    legislativePower35 (.punishment .no) (some .parliament) = .outsideScope := by
  decide

private def punishment35 : PunishmentLaw35 :=
  ⟨parliamentLaw, .yes, some (Bounds.exact 4)⟩

example : punishment35.timelyBy .yes (some (Bounds.exact 0)) (some (Bounds.exact 5))
      (some (Bounds.exact 4)) = .yes ∧
    punishment35.timelyBy .yes (some (Bounds.exact 0)) (some (Bounds.exact 5))
      (some ⟨3, 4, by decide⟩) = .unknown ∧
    punishment35.timelyBy .yes (some (Bounds.exact 0)) (some (Bounds.exact 5))
      (some (Bounds.exact 3)) = .no := by
  decide

private def inherited35 : InheritedLaw35 := ⟨.article33 .yes, .yes, .yes, .yes⟩
private def repeal35 : Change35 := ⟨.repeal, parliamentLaw, .yes, some (Bounds.exact 8)⟩

example : inherited35.continues ⟨[repeal35], true⟩
      (some (Bounds.exact 0)) (some (Bounds.exact 7)) = .yes ∧
    inherited35.continues ⟨[repeal35], true⟩
      (some (Bounds.exact 0)) (some (Bounds.exact 8)) = .no ∧
    inherited35.continues ⟨[{ repeal35 with law := stateLaw }], true⟩
      (some (Bounds.exact 0)) (some (Bounds.exact 8)) = .yes ∧
    inherited35.continues ⟨[], false⟩
      (some (Bounds.exact 0)) (some (Bounds.exact 8)) = .unknown := by
  decide

-- A person and a qualified employer are not enough without the purposes
-- specified in the text, and the article is not itself a restriction.
example :
    let roles : Roles33 := {
      armedForcesMember := .no, publicOrderForceMember := .no
      employedInBody := .yes, bodyEstablishedByState := .yes
      intelligencePurpose := .unknown, counterIntelligencePurpose := .no
      employedInTelecomSystem := .no, employedInConnectionWithTelecomSystem := .no }
    roles.covered = .unknown ∧
    ({ roles with intelligencePurpose := .no } : Roles33).covered = .no ∧
    treatmentApplies33 proposal33 (some (Bounds.exact 19840910))
      (.enacted parliamentLaw .yes .yes) = .unknown := by decide

example :
    (withinPower34 { area34 with actInSameArea := .no } none
        (.validate .punishment .yes)).status = .common .no ∧
    overdueWithoutLaw35 .yes .no (some (Bounds.exact 0)) (some (Bounds.exact 4))
      (some (Bounds.exact 4)) = .no ∧
    overdueWithoutLaw35 .yes .unknown (some (Bounds.exact 0)) (some (Bounds.exact 5))
      (some (Bounds.exact 4)) = .unknown := by decide

end IndianConstitution.PartThreeAuthority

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

-- ART 25 | PDF 45 | Individual freedom and law reservations with public conditions, Part III, and existing-law status supplied.
-- Clause (1) applies equally to persons. The Part III input records the effect
-- of other applicable provisions on the exercise at the assessment instant.
-- Explanation I classifies wearing or carrying a kirpan as Sikh profession.

inductive Religion25 where
  | hindu | sikh | jaina | buddhist | other
  deriving DecidableEq, Repr

inductive Right25 where
  | conscience
  | profess (religion : Religion25)
  | practice (religion : Religion25)
  | propagate (religion : Religion25)
  deriving DecidableEq, Repr

inductive Exercise25 where
  | exercise (right : Right25)
  | wearKirpan
  | carryKirpan
  | outsideListedRights

def right25 : Exercise25 → Option Right25
  | .exercise right => some right
  | .wearKirpan | .carryKirpan => some (.profess .sikh)
  | .outsideListedRights => none

def entitled25 (exercise : Exercise25) (conditions : PublicConditions)
    (otherPartIIIAllows : Finding) : Finding :=
  match right25 exercise with
  | none => .no
  | some _ => conditions.allow.both otherPartIIIAllows

-- Clause (2) asks whether Article 25 reserves operation of an existing law or
-- State lawmaking for a listed purpose. Existing-law status is a legal input.
-- The operation window records the established legal effect at the instant in
-- question, including the last operative instant if the law has an end.
inductive OperationEnd25 where
  | noEnd
  | through (lastOperative : Bounds)
  | unknown

structure Operation25 where
  starts : Option Bounds
  ends : OperationEnd25

def Operation25.activeAt (operation : Operation25) (instant : Nat) : Finding :=
  let started :=
    match operation.starts with
    | some start => start.atMost instant "operation start relative to assessment"
    | none => Finding.missing "operation start"
  let continues :=
    match operation.ends with
    | .noEnd => Finding.yes
    | .through last => last.atLeast instant "operation end relative to assessment"
    | .unknown => Finding.missing "operation end"
  started.both continues

inductive LawRoute25 where
  | existingOperation (existingLaw : Finding) (operation : Operation25) (instant : Nat)
  | stateLawmaking (madeByState : Finding)

def LawRoute25.qualifies : LawRoute25 → Finding
  | .existingOperation existingLaw operation instant =>
    existingLaw.both (operation.activeAt instant)
  | .stateLawmaking madeByState => madeByState

inductive ActivityDomain25 where
  | economic | financial | political | otherSecular | nonSecular

inductive LawEffect25 where
  | regulates | restricts | other

inductive LawGround25 where
  | activity (effect : LawEffect25) (domain : Option ActivityDomain25)
      (mayBeAssociatedWithReligiousPractice : Finding)
  | welfareAndReform (socialWelfare reform : Finding)
  | opening (institutionTradition : Option Religion25)
      (religiousInstitution publicCharacter allClasses allSections : Finding)

-- For (2)(b) alone, Explanation II expands both the institution reference and
-- the beneficiary reference. Class and section findings are assessed across
-- that expanded beneficiary group. Each ground concerns the same measure.
def includedInOpening25 : Option Religion25 → Finding
  | some .hindu | some .sikh | some .jaina | some .buddhist => .yes
  | some .other => .no
  | none => .missing "institution or beneficiary religious classification"

def LawGround25.qualifies (reading : PurposeReading) : LawGround25 → Finding
  | .activity effect domain associated =>
    let regulated :=
      match effect with
      | .regulates | .restricts => Finding.yes
      | .other => Finding.no
    let secular :=
      match domain with
      | some .economic | some .financial | some .political | some .otherSecular =>
        Finding.yes
      | some .nonSecular => Finding.no
      | none => Finding.missing "activity's secular character"
    (regulated.both secular).both associated
  | .welfareAndReform welfare reform => reading.accepts welfare reform
  | .opening tradition religious publicCharacter allClasses allSections =>
    ((includedInOpening25 tradition).both religious).both
      (publicCharacter.both (allClasses.both allSections))

-- Supply all asserted grounds for the law, with unknown findings for open facts.
-- The reservation answers an Article 25 question about the law's route and
-- purpose. Its effect on a particular exercise takes a separate legal finding.
def reserved25 (route : LawRoute25) (grounds : List LawGround25)
    (reading : PurposeReading) : Finding :=
  route.qualifies.both
    (grounds.foldr (fun ground answer => (ground.qualifies reading).either answer) .no)

def reservationReadings25 (route : LawRoute25) (grounds : List LawGround25) :
    ReadingReport :=
  reportReadings
    [⟨"Social welfare and reform both required", reserved25 route grounds .bothRequired⟩,
     ⟨"Social welfare or reform suffices", reserved25 route grounds .eitherSuffices⟩]

example : right25 .wearKirpan = some (.profess .sikh) ∧
    right25 .carryKirpan = some (.profess .sikh) := by decide

private def opening25 : LawGround25 :=
  .opening (some .jaina) .yes .yes .yes .yes

private def startWindow25 : Operation25 :=
  ⟨some ⟨8, 9, by decide⟩, .through ⟨10, 10, by decide⟩⟩

example :
    reserved25 (.existingOperation .yes startWindow25 8) [opening25] .bothRequired =
      .missing "operation start relative to assessment" ∧
    reserved25 (.existingOperation .yes startWindow25 10) [opening25] .bothRequired =
      .yes ∧
    reserved25 (.existingOperation .yes startWindow25 11) [opening25] .bothRequired =
      .no := by decide

example :
    reserved25 (.stateLawmaking .yes)
      [.opening (some .buddhist) .yes .no .yes .yes,
       .activity .restricts (some .nonSecular) .yes] .eitherSuffices = .no ∧
    (reservationReadings25 (.stateLawmaking .yes)
      [.welfareAndReform .yes .no]).status = .disputed := by decide

-- ART 26 | PDF 45–46 | Denominational rights with standing, public conditions, purposes, and lawful administration supplied.
-- Establishment and maintenance share the purpose test. The two readings make
-- explicit whether a qualifying institution must serve both listed purposes.
-- Management concerns the claimant's own religious affairs. The conformity
-- finding for administration concerns the applicable law at the relevant time.

structure Claimant26 where
  religiousDenomination : Finding
  sectionOfReligiousDenomination : Finding
  conditions : PublicConditions

inductive InstitutionAct26 where
  | establish | maintain

inductive Property26 where
  | movable | immovable

inductive Exercise26 where
  | institution (action : InstitutionAct26) (religious charitable : Finding)
  | manage (ownAffairs religiousMatters : Finding)
  | own (property : Property26)
  | acquire (property : Property26)
  | administer (property : Property26) (claimantsProperty inAccordanceWithLaw : Finding)

def Exercise26.qualifies (reading : PurposeReading) : Exercise26 → Finding
  | .institution _ religious charitable => reading.accepts religious charitable
  | .manage ownAffairs religiousMatters => ownAffairs.both religiousMatters
  | .own _ | .acquire _ => .yes
  | .administer _ claimantsProperty lawful => claimantsProperty.both lawful

def entitled26 (claimant : Claimant26) (exercise : Exercise26)
    (reading : PurposeReading) : Finding :=
  let standing := claimant.religiousDenomination.either claimant.sectionOfReligiousDenomination
  (standing.both claimant.conditions.allow).both (exercise.qualifies reading)

def entitlementReadings26 (claimant : Claimant26) (exercise : Exercise26) :
    ReadingReport :=
  reportReadings
    [⟨"Religious and charitable purposes both required",
       entitled26 claimant exercise .bothRequired⟩,
     ⟨"A religious or charitable purpose suffices",
       entitled26 claimant exercise .eitherSuffices⟩]

private def section26 : Claimant26 :=
  ⟨.no, .yes, ⟨.yes, .yes, .yes⟩⟩

example :
    entitled26 section26 (.acquire .immovable) .bothRequired = .yes ∧
    entitled26 section26 (.administer .immovable .yes .no) .bothRequired = .no ∧
    entitled26 section26 (.manage .no .yes) .bothRequired = .no := by decide

example :
    entitlementReadings26 section26 (.institution .maintain .yes .no) =
      ⟨[⟨"Religious and charitable purposes both required", .no⟩,
        ⟨"A religious or charitable purpose suffices", .yes⟩], .disputed⟩ :=
  by decide

example :
    entitled26 section26
      (.administer .movable .yes (.pending "competent authority" "administration permission"))
      .bothRequired =
      .pending "competent authority" "administration permission" := by decide

end IndianConstitution.FreedomOfReligion

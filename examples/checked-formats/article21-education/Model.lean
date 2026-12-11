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

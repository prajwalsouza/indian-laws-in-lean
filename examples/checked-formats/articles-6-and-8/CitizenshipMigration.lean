import Lean

namespace IndianConstitution.CitizenshipMigration

/-!
Source: pinned Legislative Department Constitution, 10 Sep 2026,
https://www.legislative.gov.in/static/uploads/2025/08/b9a933fb88c0a5afba254256bc55a3f0.pdf
Physical pp. 35–36, Articles 6, 8 and 9, independently compared 10 Dec 2026.

These are historical, conditional grounds/exclusions, never present citizenship.
Legal classifications of migration, territory, ancestry, residence,
registration and voluntary acquisition are supplied evidence. No historical event,
1935 territorial definition, residence-interruption rule or prescribed form is
inferred. Valid YYYYMMDD keys order dates; completed qualifying months below
are external calendar findings, not 30-day approximations. Articles 6 and 8
remain subject to the other Part II provisions. No alternative legal reading
is established merely by testing opposite evidence findings.
-/

inductive Finding where
  | yes | no | unknown
  deriving DecidableEq

def Finding.both : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

inductive Branch where
  | beforeJuly19 | onOrAfterJuly19 | unknown
  deriving DecidableEq

/-- Article 6(b)'s inclusive late branch; unknown migration date stays unknown. -/
def migrationBranch : Option Nat → Branch
  | none => .unknown
  | some day => if day < 19480719 then .beforeJuly19 else .onOrAfterJuly19

structure MonthBounds where
  lower : Nat
  upper : Nat
  ordered : lower ≤ upper

def sixMonths : Option MonthBounds → Finding
  | none => .unknown
  | some months =>
      if 6 ≤ months.lower then .yes else if months.upper < 6 then .no else .unknown

structure Registration6 where
  registeredAsCitizen : Finding
  /-- Separate finding that registration is legally effective for the Article6
  commencement assessment. Not a requirement that physical registration precede
  commencement: any retrospective route needs its own authority and timing. -/
  registrationEffectiveForCommencementAssessment : Finding
  byAppointedDominionOfficer : Finding
  applicationByPersonToThatOfficer : Finding
  applicationBeforeCommencement : Finding
  prescribedFormAndManner : Finding
  /-- Qualifying residence in the territory of India immediately before
  application, not ordinary residence since migration. Calendar and residence
  interpretation are external. -/
  precedingResidenceMonths : Option MonthBounds

/-- Article 6(b)(ii) and proviso; six months is necessary, never sufficient alone. -/
def Registration6.qualifies (r : Registration6) : Finding :=
  r.registeredAsCitizen.both <| r.registrationEffectiveForCommencementAssessment.both <|
    r.byAppointedDominionOfficer.both <|
    r.applicationByPersonToThatOfficer.both <| r.applicationBeforeCommencement.both <|
      r.prescribedFormAndManner.both (sixMonths r.precedingResidenceMonths)

structure Route6 where
  migratedFromSpecifiedPakistanTerritoryToIndia : Finding
  /-- Self OR either parent OR any grandparent born in India as originally
  defined in the Government of India Act 1935. That definition is not supplied. -/
  qualifyingAncestralBirth1935 : Finding
  branch : Branch
  ordinaryResidenceSinceMigration : Finding
  registration : Registration6

/-- Article 6 ground only; overriding Articles 7 and 9 are separate checks. -/
def article6 (r : Route6) : Finding :=
  r.migratedFromSpecifiedPakistanTerritoryToIndia.both <|
    r.qualifyingAncestralBirth1935.both <|
      match r.branch with
      | .beforeJuly19 => r.ordinaryResidenceSinceMigration
      | .onOrAfterJuly19 => r.registration.qualifies
      | .unknown => .unknown

structure Route8 where
  qualifyingAncestralBirth1935 : Finding
  ordinarilyResidingOutsideIndiaAs1935Defined : Finding
  registeredAsCitizen : Finding
  byIndianDiplomaticOrConsularRepresentativeInResidenceCountry : Finding
  applicationByPersonToThatRepresentative : Finding
  prescribedFormAndManner : Finding

/-- Article 8 permits application before OR after commencement. There is no
Article 6 six-month or pre-commencement application condition in this rule. -/
def article8 (r : Route8) : Finding :=
  r.qualifyingAncestralBirth1935.both <|
    r.ordinarilyResidingOutsideIndiaAs1935Defined.both <|
      r.registeredAsCitizen.both <|
        r.byIndianDiplomaticOrConsularRepresentativeInResidenceCountry.both <|
          r.applicationByPersonToThatRepresentative.both r.prescribedFormAndManner

/-- Article 9 bars citizenship by virtue of Articles 5, 6 or 8 only on the
supplied voluntary acquisition finding. Foreign citizenship alone is insufficient
to establish that finding. No acquisition date or current cessation is inferred. -/
def article9Bar (foreignCitizenshipAcquired voluntarilyAcquired : Finding) : Finding :=
  foreignCitizenshipAcquired.both voluntarilyAcquired

private def registered : Registration6 :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, some ⟨6, 6, by decide⟩⟩
private def lateRoute : Route6 :=
  ⟨.yes, .yes, .onOrAfterJuly19, .no, registered⟩
private def overseas : Route8 := ⟨.yes, .yes, .yes, .yes, .yes, .yes⟩

example : migrationBranch (some 19480718) = .beforeJuly19 ∧
    migrationBranch (some 19480719) = .onOrAfterJuly19 ∧
    migrationBranch none = .unknown := by decide
example : article6 lateRoute = .yes ∧
    article6 { lateRoute with branch := .beforeJuly19 } = .no ∧
    article6 { lateRoute with qualifyingAncestralBirth1935 := .unknown } = .unknown :=
  by decide
example : Registration6.qualifies
    { registered with precedingResidenceMonths := some ⟨5, 5, by decide⟩ } = .no ∧
    Registration6.qualifies
      { registered with precedingResidenceMonths := some ⟨5, 6, by decide⟩ } = .unknown ∧
    Registration6.qualifies { registered with registeredAsCitizen := .unknown } = .unknown ∧
    Registration6.qualifies { registered with applicationBeforeCommencement := .no } = .no :=
  by decide
example : article8 overseas = .yes ∧
    article8 { overseas with registeredAsCitizen := .no } = .no ∧
    article8 { overseas with prescribedFormAndManner := .unknown } = .unknown := by decide
example : article9Bar .yes .yes = .yes ∧ article9Bar .yes .no = .no ∧
    article9Bar .yes .unknown = .unknown := by decide

example : article6 { lateRoute with branch := .beforeJuly19, ordinaryResidenceSinceMigration := .yes } = .yes ∧
    article6 { lateRoute with branch := .beforeJuly19, ordinaryResidenceSinceMigration := .unknown } = .unknown ∧
    article6 { lateRoute with migratedFromSpecifiedPakistanTerritoryToIndia := .unknown } =
      .unknown ∧
    article8 { overseas with qualifyingAncestralBirth1935 := .unknown } = .unknown := by decide

-- Application before commencement does not settle effective registration then.
example : Registration6.qualifies
    { registered with registrationEffectiveForCommencementAssessment := .unknown } = .unknown ∧
    Registration6.qualifies
      { registered with registrationEffectiveForCommencementAssessment := .no } = .no ∧
    article6 { lateRoute with registration :=
      { registered with registrationEffectiveForCommencementAssessment := .unknown } } =
      .unknown := by decide

end IndianConstitution.CitizenshipMigration

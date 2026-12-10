-- Public WIP: source, scope and limits in SOURCES.md#education-act.
/-!
# Free education after a Section 4 admission

Right of Children to Free and Compulsory Education Act, 2009, §4, in
[India Code, printed p. 5](https://www.indiacode.nic.in/bitstream/123456789/15938/1/the_right_of_children_to_free_and_compulsory_education_act%2C_2009.pdf#page=5).
Section 2(c), (f) is relevant to scope and the meaning of elementary education.

This uses supplied legal scope facts for the admission and follow-up
separately. It does not decide the disputed scope of a first application
after age fourteen, jurisdiction, applicable exceptions or the content of
prescribed training. It is not a conclusion about Article 21A itself.
-/

namespace RightToEducationSection4

inductive Finding where
  | yes | no | unresolved
  deriving DecidableEq, Repr

def all : Finding → Finding → Finding
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unresolved

def any : Finding → Finding → Finding
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unresolved

structure AdmissionFacts where
  applicableChildAtAdmission : Finding
  aboveSixAtAdmission : Finding
  neverAdmittedToSchool : Finding
  admittedButCouldNotCompleteElementary : Finding

/-- The body of §4 calls for admission to an age-appropriate class.
Whether the Act's definition of child is satisfied stays an input. -/
def ageAppropriateAdmission (facts : AdmissionFacts) : Finding :=
  all (all facts.applicableChildAtAdmission facts.aboveSixAtAdmission)
    (any facts.neverAdmittedToSchool facts.admittedButCouldNotCompleteElementary)

/-- The first proviso concerns special training on direct placement.
Prescribed manner and limits are outside this model. -/
def specialTrainingEntitlement (section4Applies directAgeAppropriatePlacement : Finding) : Finding :=
  all section4Applies directAgeAppropriatePlacement

structure ContinueFacts where
  admittedUnderSection4 : Finding
  elementaryEducationNotYetComplete : Finding
  ageNowInCompletedYears : Option Nat

/-- The second proviso depends on how the child was admitted and whether
elementary education is complete. It imposes no new age-14 cutoff. A negative
result means only that this proviso does not apply on these facts. -/
def continuationEntitlement (facts : ContinueFacts) : Finding :=
  all facts.admittedUnderSection4 facts.elementaryEducationNotYetComplete

example : ageAppropriateAdmission ⟨.yes, .yes, .yes, .no⟩ = .yes := rfl
example : ageAppropriateAdmission ⟨.yes, .yes, .no, .yes⟩ = .yes := rfl
example : ageAppropriateAdmission ⟨.yes, .no, .yes, .no⟩ = .no := rfl
example : ageAppropriateAdmission ⟨.unresolved, .yes, .yes, .no⟩ = .unresolved := rfl
example : ageAppropriateAdmission ⟨.yes, .yes, .no, .no⟩ = .no := rfl
example : specialTrainingEntitlement .yes .yes = .yes := rfl
example : specialTrainingEntitlement .yes .unresolved = .unresolved := rfl
example : continuationEntitlement ⟨.yes, .yes, some 14⟩ = .yes := rfl
example : continuationEntitlement ⟨.yes, .yes, some 16⟩ = .yes := rfl
example : continuationEntitlement ⟨.yes, .no, some 16⟩ = .no := rfl
example : continuationEntitlement ⟨.unresolved, .yes, some 16⟩ = .unresolved := rfl
example : continuationEntitlement ⟨.no, .yes, some 16⟩ = .no := rfl

theorem continuationDoesNotDependOnCurrentAge (admitted incomplete : Finding)
    (firstAge secondAge : Option Nat) :
    continuationEntitlement ⟨admitted, incomplete, firstAge⟩ =
    continuationEntitlement ⟨admitted, incomplete, secondAge⟩ := rfl

end RightToEducationSection4

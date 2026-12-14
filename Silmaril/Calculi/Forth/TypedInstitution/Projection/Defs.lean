module

public import Silmaril.Calculi.Forth.TypedInstitution.Erasure.Thms
public import Silmaril.Calculi.Forth.Institution.Observed.Thms

/-! # Projecting the observations of parallel typed Forth programs -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open Typed (Shape)

variable {T : Type} {X : Signature T} {D : Type*} {sig : D → Signature T} {k : Fragment}
  (B : Observation k sig) {O : D → Shape T → Shape T → Type*}

/-- Each shape pair has its own output type and observation relation.
One full result may be discarded or give several visible results. -/
def Observation.project (view : ∀ d i o, B.Result d i o → O d i o → Prop) : Observation k sig where
  Result := O
  behavior d i o a := {y | ∃ x ∈ B.behavior d a, view d i o x y}

def Observation.encode (f : ∀ d i o, B.Result d i o → O d i o) : Observation k sig :=
  B.project (fun d i o x y => f d i o x = y)

theorem Model.behavior_encode (m : Model X sig) (f : ∀ d i o, B.Result d i o → O d i o)
    {i o} (a : Arrow k X i o) : m.behavior (B.encode f) a = f m.target i o '' m.behavior B a := rfl

namespace Erasure

variable (A : RawObservation sig) (legal : ∀ d, Shape T → A.Result d → Prop)
  (view : ∀ d i o, A.Result d → O d i o → Prop)

/-- Guard before projecting, so the test can still refer to hidden inputs. -/
def projected (i o : Shape T) : RawObservation sig :=
  (atInput A legal i).project (fun d => view d i o)

theorem projected_sat_iff (m : Model X sig) (s : Sentence k X) :
    m.Sat ((guarded A k legal).project view) s ↔
      m.erase.Sat (projected A legal view s.input s.output) s.erase := by
  rcases s with ⟨_, _, p | p⟩ <;> rfl

end Erasure
end Silmaril.Calculi.Forth.TypedInstitution

module

public import Silmaril.Calculi.Forth.TypedInstitution.Thms

/-! Untyped equations can be tested on all inputs or on an interface selected
by the source shape. Restrict the realizations to type-preserving maps. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution
open Typed (Shape)

universe u v
variable {T : Type} {X Y : Signature T} {k : Fragment} {D : Type u} {sig : D → Signature T}

abbrev RawObservation (sig : D → Signature T) := Institution.Observation.{u, v} (Signature.alphabet ∘ sig)

namespace Erasure

variable (B : RawObservation sig)

/-- Test the erased code with exactly the same observations as the untyped institution. -/
def all (k : Fragment) : Observation k sig where
  Result d _ _ := B.Result d
  behavior d _ _ a := B.behavior d a.code

/-- Fix one input shape and keep outcomes whose input meets the predicate. -/
def atInput (legal : ∀ d, Shape T → B.Result d → Prop) (i : Shape T) : RawObservation sig where
  Result := B.Result
  behavior d ws := {x | legal d i x ∧ x ∈ B.behavior d ws}

/-- The typed assertion supplies the input shape. Errors on legal inputs are retained. -/
def guarded (k : Fragment) (legal : ∀ d, Shape T → B.Result d → Prop) : Observation k sig where
  Result d _ _ := B.Result d
  behavior d i _ a := (atInput B legal i).behavior d a.code

/-- Keep every raw sentence, but permit only type-preserving name realizations. -/
def room (X : Signature T) : Room.{0, u, u} :=
  ⟨Institution.Sentence X.alphabet, Cat.of (Discrete (Model X sig)), fun m => m.as.erase.Sat B⟩

def restricted : Inst.{1, 0, 0, u, u} where
  Sign := Signature T
  I :=
    { obj := room B
      map f := ⟨Institution.translate f.map, Discrete.functor (fun m => Discrete.mk (Model.reduct f m)),
        fun m s => Institution.Model.satisfaction B f.map m.as.erase s⟩
      map_id X := Corridor.ext (Institution.translate_id X.alphabet) (Discrete.functor_ext fun _ => rfl)
      map_comp f g := Corridor.ext (Institution.translate_comp f.map g.map)
        (Discrete.functor_ext fun _ => rfl) }

/-- Unrestricted raw realizations over the same signature base. -/
def raw : Inst.{1, 0, 0, u, u} where
  Sign := Signature T
  I := Signature.forget T ⋙ B.rooms

end Erasure
end Silmaril.Calculi.Forth.TypedInstitution

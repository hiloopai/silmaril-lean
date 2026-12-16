module

public import Silmaril.SSA.HeapLocal.Elgot.Thms
public import Silmaril.Semantics.Calco2019.CompleteElgot.Thms

/-! # Chosen coproducts and iteration on the Mathlib Kleisli category -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open HeapSlice CategoryTheory Limits
variable (A : Type) [DecidableEq A]

/-- The actual coproducts in the heap slice. -/
def sums : Calco2019.Coproducts (Obj A) where
  sum := plus
  inl := injL _ _
  inr := injR _ _
  isColimit _ _ := BinaryCofan.IsColimit.mk _ (fun f g => copair f g)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ m h k => (copair_unique m).symm.trans (congrArg₂ copair h k))

variable [Infinite A]

abbrev KleisliObj (b : Bool) := Kleisli (monad A b)

noncomputable abbrev kSums := (sums A).kleisli (monad A true)

variable {A} {b : Bool} {X Y Z : KleisliObj A b}

def arrow (f : X ⟶ Y) : Arr b X.of Y.of := f.of

theorem arrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) : arrow (f ≫ g) = kc (arrow f) (arrow g) :=
  congrArg (arrow f).comp ((triple A b).monad_extend g.of)

theorem arrow_id (X : KleisliObj A b) : arrow (𝟙 X) = HeapLocal.unit b X.of := rfl

theorem arrow_pure {U V : Obj A} (f : U ⟶ V) :
    arrow ((Kleisli.Adjunction.toKleisli (monad A b)).map f) = ret b f := rfl

variable {P Q : KleisliObj A true}

noncomputable def dagger (f : P ⟶ (kSums A).sum Q P) : P ⟶ Q := ⟨iter (arrow f)⟩

theorem arrow_dagger (f : P ⟶ (kSums A).sum Q P) : arrow (dagger f) = iter (arrow f) := rfl

end Silmaril.SSA.HeapLocal

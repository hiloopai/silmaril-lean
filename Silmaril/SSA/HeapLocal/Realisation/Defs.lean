module

public import Silmaril.SSA.HeapLocal.State.Thms
public import Silmaril.SSA.HeapLocal.Complete.Defs
public import Mathlib.CategoryTheory.Idempotents.Karoubi

/-! # Mapping the local Kleisli category into global state with footprint checks -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Realisation

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool}

abbrev StateObj (A : Type) [DecidableEq A] [Infinite A] := Kleisli (globalMonad A)

abbrev obj (X : KleisliObj A b) : StateObj A :=
  .mk _ ((forget A (Heap A)).obj X.of)

theorem realise_smul {X : Obj A} (π : FinPerm A) (a : T b X) :
    realise (π • a) = π • realise a := by
  apply Subtype.ext; funext w
  change onExtensions (π • a) w = π • onExtensions a (π⁻¹ • w)
  rw [onExtensions_smul, smul_inv_smul]

variable {X Y Z : KleisliObj A b}

/-- Apply the canonical realiser at each input. -/
noncomputable def send (f : X ⟶ Y) : obj X ⟶ obj Y :=
  ⟨⟨fun x => realise (arrow f x), fun π x =>
    (congrArg realise ((arrow f).map_smul π x)).trans (realise_smul π (arrow f x)), fun _ => rfl⟩⟩

/-- Forget currying, leaving both the input state and value as arguments. -/
def run {U V : StateObj A} (f : U ⟶ V) : StateK A U.of V.of := uncurry₀ f.of

theorem run_send (f : X ⟶ Y) : run (send f) = realiseK (arrow f) := rfl

theorem run_ext {U V : StateObj A} {f g : U ⟶ V} (h : run f = run g) : f = g :=
  Kleisli.hom_ext (Hom.ext fun x => congrArg (fun k : StateK A U.of V.of => k.at x) h)

theorem run_comp {U V W : StateObj A} (f : U ⟶ V) (g : V ⟶ W) :
    run (f ≫ g) = (run f).comp (run g) :=
  congrArg (fun h => uncurry₀ (Hom.comp f.of h)) ((globalTriple A).monad_extend g.of)

theorem send_comp (f : X ⟶ Y) (g : Y ⟶ Z) : send (f ≫ g) = send f ≫ send g := by
  apply run_ext
  rw [run_comp, run_send, run_send, run_send, arrow_comp]
  exact (realiseK_comp (arrow f) (arrow g)).symm

theorem send_injective : Function.Injective (send (X := X) (Y := Y)) := fun _ _ h =>
  Kleisli.hom_ext (realiseK_injective (congrArg run h))

end Silmaril.SSA.HeapLocal.Realisation

module

public import Silmaril.SSA.HeapLocal.Realisation.Defs

/-!
# Faithful framed realisation

New categorical form of the continuation law in Neel Krishnaswami's
`notes/heap-monad.md` §6. Split the idempotent that checks the input
footprint in the Kleisli category of the nominal global monad.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Realisation

open _root_.SSA HeapSlice CategoryTheory Idempotents
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool}

noncomputable def checked (X : KleisliObj A b) : Karoubi (StateObj A) where
  X := obj X
  p := send (𝟙 X)
  idem := by rw [← send_comp, Category.id_comp]

noncomputable def checkedMap {X Y : KleisliObj A b} (f : X ⟶ Y) : checked X ⟶ checked Y :=
  ⟨send f, by
    change send (𝟙 X) ≫ send f ≫ send (𝟙 Y) = send f
    rw [← send_comp, ← send_comp, Category.comp_id, Category.id_comp]⟩

/-- Composition is ordinary global sequencing. Identities are footprint checks. -/
noncomputable def functor (A : Type) [DecidableEq A] [Infinite A] (b : Bool) :
    KleisliObj A b ⥤ Karoubi (StateObj A) where
  obj := checked
  map := checkedMap
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ (send_comp f g)

instance : (functor A b).Faithful where
  map_injective e := send_injective (congrArg Karoubi.Hom.f e)

theorem run_functor {X Y : KleisliObj A b} (f : X ⟶ Y) :
    run ((functor A b).map f).f = realiseK (arrow f) := rfl

theorem checked_join (X : KleisliObj A b) (x : X.of) {w g : Heap A}
    (h : SepAlg.Join (X.of.fp x) g w) :
    (run (checked X).p).val (w, x) = Out.ok ∅ (w, x) := by
  change onExtensions (HeapLocal.unit b X.of x) w = _
  rw [onExtensions_join _ h, h.2]
  exact frame_ok x g (Finset.disjoint_empty_left _)

theorem checked_outside (X : KleisliObj A b) (x : X.of) (w : Heap A)
    (h : ¬ ∃ g, SepAlg.Join (X.of.fp x) g w) :
    (run (checked X).p).val (w, x) = Out.fail := by
  change onExtensions (HeapLocal.unit b X.of x) w = _
  unfold onExtensions
  exact dite_eq_right h

end Silmaril.SSA.HeapLocal.Realisation

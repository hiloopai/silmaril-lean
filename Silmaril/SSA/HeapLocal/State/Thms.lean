module

public import Silmaril.SSA.HeapLocal.Frame.Thms
public import Silmaril.SSA.HeapSlice.Over
import Silmaril.Proofs.SSA.HeapLocal.State

/-! # Neel Krishnaswami's global state transformer on nominal sets, §5.1 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A U : Type} [DecidableEq A] [Infinite A] [Nominal A U]

theorem global_supported (π : FinPerm A) (c : Global A U) :
    FsFun A (fun h => π • c.val (π⁻¹ • h)) :=
  Proofs.global_supported π c

instance : SMul (FinPerm A) (Global A U) where
  smul π c := ⟨fun h => π • c.val (π⁻¹ • h), global_supported π c⟩

theorem Global.apply_smul (π : FinPerm A) (c : Global A U) (w : Heap A) :
    (π • c).val w = π • c.val (π⁻¹ • w) := rfl

instance : Nominal A (Global A U) where
  one_smul c := Subtype.ext (funext fun w => by simp [Global.apply_smul])
  mul_smul π σ c := Subtype.ext (funext fun w => by simp [Global.apply_smul, mul_smul])
  exists_supports c := by
    obtain ⟨s, hs⟩ := c.property
    exact ⟨s, fun π h => Subtype.ext (funext fun w => by rw [Global.apply_smul, hs π h, smul_inv_smul])⟩

theorem Global.eval_smul (π : FinPerm A) (c : Global A U) (w : Heap A) :
    (π • c).val (π • w) = π • c.val w := by rw [Global.apply_smul, inv_smul_smul]

variable {V : Type} [Nominal A V]

/-- Uncurry a finitely supported function into global computations. -/
def StateK.ofSupported (f : U → Global A V) (hf : FsFun A f) : StateK A U V :=
  ⟨fun p => (f p.2).val p.1, ⟨hf.choose, fun π h p => by
    change _ = (f (π • p.2)).val (π • p.1)
    rw [← hf.choose_spec π h, Global.eval_smul]⟩⟩

theorem StateK.at_supported (k : StateK A U V) : FsFun A k.at :=
  ⟨k.property.choose, fun π h x => Subtype.ext (funext fun w => by
    change π • k.val (π⁻¹ • w, x) = k.val (w, π • x)
    rw [k.property.choose_spec π h]; simp)⟩

/-- Joint finite support in the state-passing presentation is exactly finite support
of the curried function for the conjugation action. -/
noncomputable def StateK.curryEquiv : StateK A U V ≃ {f : U → Global A V // FsFun A f} where
  toFun k := ⟨k.at, k.at_supported⟩
  invFun f := StateK.ofSupported f.val f.property
  left_inv _ := rfl
  right_inv _ := rfl

theorem realises_continuation {X Y : Obj A} {b : Bool} {a : T b X} {c : Global A X}
    {f : Hom X (T b Y)} (k : X → Global A Y) (hs : FsFun A k)
    (hc : Realises c a) (hk : ∀ x, Realises (k x) (f x)) :
    Realises (c.bind (StateK.ofSupported k hs)) (extend f a) :=
  realises_extend hc hk

variable {X Y Z : NomSet A}

/-- The global state object with the conjugation action. -/
@[implicit_reducible] def T₀ (X : NomSet A) : NomSet A := nominalSet A (Global A X)

noncomputable def unit₀ (X : NomSet A) : Hom X (T₀ X) where
  toFun := Global.pure
  map_fp _ := rfl
  map_smul π x := Subtype.ext (funext fun w => by
    change Out.ok ∅ (w, π • x) = π • Out.ok ∅ (π⁻¹ • w, x)
    simp)

theorem uncurry_smul (f : Hom X (T₀ Y)) (π : FinPerm A) (p : Heap A × X) :
    π • (f p.2).val p.1 = (f (π • p).2).val (π • p).1 := by
  change _ = (f (π • p.2)).val (π • p.1)
  rw [f.map_smul]; exact (Global.eval_smul π (f p.2) p.1).symm

def uncurry₀ (f : Hom X (T₀ Y)) : StateK A X Y :=
  ⟨fun p => (f p.2).val p.1, FsFun.of_equivariant (uncurry_smul f)⟩

noncomputable def extend₀ (f : Hom X (T₀ Y)) : Hom (T₀ X) (T₀ Y) where
  toFun c := Global.bind c (uncurry₀ f)
  map_fp _ := rfl
  map_smul π c := Subtype.ext (funext fun w =>
    (Out.bind_smul (uncurry₀ f).property (uncurry₀ f).property π (uncurry_smul f π) (c.val (π⁻¹ • w))).symm)

theorem unit_extend₀ (f : Hom X (T₀ Y)) : (unit₀ X).comp (extend₀ f) = f :=
  Hom.ext fun x => Global.pure_bind x (uncurry₀ f)

theorem extend_unit₀ (X : NomSet A) : extend₀ (unit₀ X) = Hom.id (T₀ X) :=
  Hom.ext fun c => Global.bind_ret c

theorem extend_comp₀ (f : Hom X (T₀ Y)) (g : Hom Y (T₀ Z)) :
    (extend₀ f).comp (extend₀ g) = extend₀ (f.comp (extend₀ g)) :=
  Hom.ext fun c => Global.bind_assoc c (uncurry₀ f) (uncurry₀ g)

noncomputable def globalTriple (A : Type) [DecidableEq A] [Infinite A] :
    Calco2019.KleisliTriple (NomSet A) where
  obj := T₀
  unit := unit₀
  extend := extend₀
  unit_extend := unit_extend₀
  extend_unit := extend_unit₀
  extend_comp := extend_comp₀

noncomputable abbrev globalMonad (A : Type) [DecidableEq A] [Infinite A] :
    CategoryTheory.Monad (NomSet A) := (globalTriple A).monad

end Silmaril.SSA.HeapLocal

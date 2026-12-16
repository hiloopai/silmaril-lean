module

public import Silmaril.SSA.HeapLocal.Outcomes.Thms

/-! # Local computation and substitution, Neel Krishnaswami's heap note §§4.1–4.2 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

instance : Nominal A (Local b X) where
  smul π a := ⟨π • a.heap, π • a.run, outcome_smul π a.valid⟩
  one_smul _ := Local.ext (one_smul _ _) (one_smul _ _)
  mul_smul π σ _ := Local.ext (mul_smul π σ _) (mul_smul π σ _)
  exists_supports a := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) (a.heap, a.run)
    exact ⟨s, fun π h => Local.ext (congrArg Prod.fst (hs π h)) (congrArg Prod.snd (hs π h))⟩

/-- `false` is the total monad of §4.1. `true` adds one bottom per heap (§4.5). -/
@[implicit_reducible] def T (b : Bool) (X : Obj A) : Obj A where
  carrier := Local b X
  fp := Local.heap
  fp_smul _ _ := rfl

def bottom (X : Obj A) (h : Heap A) : T true X := ⟨h, Out.fail, .failure rfl⟩

def unit (b : Bool) (X : Obj A) : Hom X (T b X) where
  toFun x := ⟨X.fp x, Out.ok ∅ x, .success ∅ x Finset.sdiff_subset⟩
  map_smul π x := Local.ext (X.fp_smul π x) (by change Out.ok ∅ (π • x) = π • Out.ok ∅ x; simp)
  map_fp _ := rfl

theorem run_smul (f : Hom X (T b Y)) (π : FinPerm A) (x : X) :
    π • (f x).run = (f (π • x)).run :=
  congrArg Local.run (f.map_smul π x).symm

theorem run_supported (f : Hom X (T b Y)) : FsFun A (fun x => (f x).run) :=
  FsFun.of_equivariant (run_smul f)

/-- Kleisli extension keeps the initial footprint. -/
noncomputable def extend (f : Hom X (T b Y)) : Hom (T b X) (T b Y) where
  toFun a := ⟨a.heap, Out.bind a.run (fun x => (f x).run),
    outcome_bind a.valid (run_smul f) fun x => by rw [← f.map_fp]; exact (f x).valid⟩
  map_smul π a := Local.ext rfl (Out.bind_smul (run_supported f) (run_supported f) π (run_smul f π) a.run).symm
  map_fp _ := rfl

noncomputable def map (b : Bool) (f : Hom X Y) : Hom (T b X) (T b Y) :=
  extend (f.comp (unit b Y))

end Silmaril.SSA.HeapLocal

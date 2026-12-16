module

public import Silmaril.SSA.HeapSlice.Limits
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms

/-!
# Pure parameters, points-to and predicate objects

Neel Krishnaswami's *ssa-v2*, `notes/heap-monad.md` §§2.1, 2.5–6.
For an underlying *function*, inclusion of the heap predicates must be
supplemented by equivariance where the source predicate is inhabited.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A W B C : Type} [Nominal A W] [DecidableEq A]

/-- Own exactly one cell, whose value may itself be a name. -/
@[implicit_reducible] def pts (A : Type) [DecidableEq A] : Obj A where
  carrier := A × Val A
  fp p := Heap.single p.1 p.2
  fp_smul π p := (Heap.smul_single π p.1 p.2).symm

/-- Add a nominal parameter without changing the footprint. -/
@[implicit_reducible] def param (B : Type) [Nominal A B] (X : Family A W) : Family A W where
  carrier := B × X
  fp p := X.fp p.2
  fp_smul π p := X.fp_smul π p.2

namespace Split.Monoid
variable {R : Split A W} (M : R.Monoid) (B C : Type) [Nominal A B] [Nominal A C]

def pureTensor (X : Family A W) : R.tensor (M.pure B) X ≅ param B X where
  hom := ⟨fun p => (p.fst, p.snd), fun _ _ => rfl, fun p => R.unique (M.comm (M.unit _)) p.join⟩
  inv := ⟨fun p => ⟨p.1, p.2, X.fp p.2, M.comm (M.unit _)⟩,
    fun _ _ => Pair.ext rfl rfl, fun _ => rfl⟩
  hom_inv_id := Hom.ext fun _ => Pair.ext rfl rfl
  inv_hom_id := rfl

def pureProduct : R.tensor (M.pure B) (M.pure C) ≅ M.pure (B × C) :=
  M.pureTensor B (M.pure C)

end Split.Monoid

/-- Equivariant heap predicates parameterized by values. -/
abbrev Spec (A W B : Type) [Nominal A W] [DecidableEq A] [Nominal A B] :=
  Predicate (param B (base A W))

namespace Spec
variable [Nominal A B] [Nominal A C] (P : Spec A W B) (Q : Spec A W C) (f : B → C)

def Preserves : Prop := ∀ b h, P (b, h) → Q (f b, h)
def EquivariantOn : Prop := ∀ (π : FinPerm A) b, (∃ h, P (b, h)) → f (π • b) = π • f b

def map (ok : Preserves P Q f) (eqv : EquivariantOn P f) : P.sub ⟶ Q.sub where
  toFun x := ⟨(f x.val.1, x.val.2), ok _ _ x.property⟩
  map_smul π x := Subtype.ext (Prod.ext (eqv π _ ⟨_, x.property⟩) rfl)
  map_fp _ := rfl

theorem necessary (m : P.sub ⟶ Q.sub) (hm : ∀ x, (m x).val.1 = f x.val.1) :
    EquivariantOn P f := by
  rintro π b ⟨h, k⟩; let x : P.sub := ⟨(b, h), k⟩
  exact (hm (π • x)).symm.trans ((congrArg (fun z : Q.sub => z.val.1) (Hom.map_smul m π x)).trans
    (congrArg (π • ·) (hm x)))

/-- With inclusion, this extra condition is necessary and sufficient. -/
theorem exists_map_iff (ok : Preserves P Q f) :
    (∃ m : P.sub ⟶ Q.sub, ∀ x, (m x).val.1 = f x.val.1) ↔ EquivariantOn P f :=
  ⟨fun ⟨m, h⟩ => necessary P Q f m h, fun eqv => ⟨map P Q f ok eqv, fun _ => rfl⟩⟩

theorem map_eq_iff (g : B → C) (p : Preserves P Q f) (q : Preserves P Q g)
    (u : EquivariantOn P f) (v : EquivariantOn P g) :
    map P Q f p u = map P Q g q v ↔ ∀ b, (∃ h, P (b, h)) → f b = g b :=
  ⟨fun e b ⟨h, k⟩ => congrArg (fun x : Q.sub => x.val.1) (congr_apply e ⟨(b, h), k⟩),
    fun e => Hom.ext fun x => Subtype.ext (Prod.ext (e _ ⟨_, x.property⟩) rfl)⟩

/-- The always-true predicate on names and heaps. -/
def allNames : Spec ℕ (Heap ℕ) ℕ := ⟨fun _ => True, fun _ _ h => h⟩

/-- The constant name satisfies inclusion but fails under the swap of 0 and 1. -/
theorem constant_name_counterexample :
    Preserves allNames allNames (fun _ => 0) ∧
    ¬∃ m : allNames.sub ⟶ allNames.sub, ∀ x, (m x).val.1 = 0 := by
  refine ⟨fun _ _ _ => trivial, fun ⟨m, h⟩ => ?_⟩
  have k := necessary allNames allNames (fun _ => 0) m h (FinPerm.swap 0 1) 0 ⟨Heap.empty, trivial⟩
  exact Nat.zero_ne_one k

end Spec
end Silmaril.SSA.HeapSlice

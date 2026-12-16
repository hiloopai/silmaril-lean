module

public import Silmaril.SSA.IndexedProducts.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Sum

/-! # Binary representations of dependent tuples and tagged alternatives -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {n : Nat}

theorem fold_empty {α : Type u} (z : α) (b : α → α → α) (a : Fin 0 → α) :
    fold z b a = z := rfl

theorem fold_singleton {α : Type u} (z : α) (b : α → α → α) (a : Fin 1 → α) :
    fold z b a = a 0 := rfl

theorem fold_pair {α : Type u} (z : α) (b : α → α → α) (a : Fin 2 → α) :
    fold z b a = b (a 0) (a 1) := rfl

theorem fold_step {α : Type u} (z : α) (b : α → α → α) (a : Fin (n + 2) → α) :
    fold z b a = b (a 0) (fold z b (Fin.tail a)) := rfl

/-- Tag zero goes left and a successor tag goes right with its predecessor. -/
def splitVariant (A : Fin (n + 1) → Type u) : Variant A ≃ A 0 ⊕ Variant (Fin.tail A) where
  toFun x := Fin.cases (motive := fun i => A i → A 0 ⊕ Variant (Fin.tail A))
    Sum.inl (fun i a => Sum.inr ⟨i, a⟩) x.1 x.2
  invFun := Sum.elim (fun a => ⟨0, a⟩) (fun x => ⟨x.1.succ, x.2⟩)
  left_inv := by
    rintro ⟨i, a⟩
    cases i using Fin.cases <;> rfl
  right_inv x := by cases x <;> rfl

/-- Encode and decode a tuple in an unpadded binary product. -/
def prodEquiv : {k : Nat} → (A : Fin k → Type u) → Tuple A ≃ BProd A
  | 0, A => Equiv.equivPUnit (Tuple A)
  | 1, A => Equiv.piUnique A
  | _ + 2, A => (Fin.consEquiv A).symm.trans
      ((Equiv.refl (A 0)).prodCongr (prodEquiv (Fin.tail A)))

/-- Encode and decode a tagged payload in an unpadded binary sum. -/
def sumEquiv : {k : Nat} → (A : Fin k → Type u) → Variant A ≃ BSum A
  | 0, A => Equiv.equivPEmpty (Variant A)
  | 1, A => Equiv.uniqueSigma A
  | _ + 2, A => (splitVariant A).trans
      ((Equiv.refl (A 0)).sumCongr (sumEquiv (Fin.tail A)))

/-- Apply a map to each field in the binary representation. -/
def prodMap : {k : Nat} → {A : Fin k → Type u} → {B : Fin k → Type v} →
    (∀ i, A i → B i) → BProd A → BProd B
  | 0, _, _, _, _ => PUnit.unit
  | 1, _, _, f, x => f 0 x
  | _ + 2, _, _, f, x => (f 0 x.1, prodMap (Fin.tail f) x.2)

/-- Map only the selected payload, preserving every left/right tag. -/
def sumMap : {k : Nat} → {A : Fin k → Type u} → {B : Fin k → Type v} →
    (∀ i, A i → B i) → BSum A → BSum B
  | 0, _, _, _, x => PEmpty.elim x
  | 1, _, _, f, x => f 0 x
  | _ + 2, _, _, f, x => Sum.map (f 0) (sumMap (Fin.tail f)) x

end Silmaril.SSA.IndexedProducts

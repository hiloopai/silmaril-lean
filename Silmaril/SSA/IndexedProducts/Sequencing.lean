module

public import Silmaril.SSA.IndexedProducts.Thms

/-! # Left-to-right evaluation of heterogeneous fields -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {M : Type u → Type v} [Monad M]

/-- Read fields in order, building a dependent tuple. -/
def sequence : {n : Nat} → {A : Fin n → Type u} → (∀ i, M (A i)) → M (Tuple A)
  | 0, _, _ => pure (fun i => i.elim0)
  | _ + 1, A, t => do
    let x ← t 0
    let xs ← sequence (Fin.tail t)
    pure (Fin.cons (α := A) x xs)

/-- Evaluate the binary expansion. No administrative bind on a singleton. -/
def sequenceBinary : {n : Nat} → {A : Fin n → Type u} → (∀ i, M (A i)) → M (BProd A)
  | 0, _, _ => pure PUnit.unit
  | 1, _, t => t 0
  | _ + 2, _, t => do
    let x ← t 0
    let xs ← sequenceBinary (Fin.tail t)
    pure (x, xs)

end Silmaril.SSA.IndexedProducts

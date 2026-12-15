module

/-!
# Ordered finite arities

New shared constructions for the binary types in Neel Krishnaswami's
*λ_iter, EEC with iteration, and the label calculus*, §§1–3,
and *λ_SSA, ordinary SSA, and the label calculus*, §§1–3.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v

/-- Unpadded right fold. The nullary constructor occurs only for the empty family. -/
def fold {α : Type u} (nil : α) (bin : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => nil
  | 1, a => a 0
  | _ + 2, a => bin (a 0) (fold nil bin (fun i => a i.succ))

variable {n : Nat}

/-- Ordered, possibly heterogeneous fields. -/
abbrev Tuple (A : Fin n → Type u) := (i : Fin n) → A i

/-- The tag is retained even when two payload types coincide. -/
abbrev Variant (A : Fin n → Type u) := Sigma A

abbrev BProd (A : Fin n → Type u) := fold PUnit Prod A

abbrev BSum (A : Fin n → Type u) := fold PEmpty Sum A

/-- A binary expansion with a chosen raw spelling for every normal form.
The other composite need not be the identity on raw syntax. -/
structure Split (Raw : Type u) (Normal : Type v) where
  expand : Raw → Normal
  quote : Normal → Raw
  expand_quote : ∀ x, expand (quote x) = x

end Silmaril.SSA.IndexedProducts

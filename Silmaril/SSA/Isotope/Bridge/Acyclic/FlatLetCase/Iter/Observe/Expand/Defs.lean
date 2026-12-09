module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Defs

/-! # Expanding a row along its sum parameter

Take a row `j` whose parameter has type `B + C`. **State expansion**
replaces it by two rows, `jL : B` and `jR : C`:
- row `jL` runs `j`'s block with its parameter read as `inl x`, and row `jR`
  with it read as `inr x`;
- every jump `br j a` becomes `let x := a; case x { y ⇒ br jL y } { z ⇒ br jR z }`.
  The operand `a` is evaluated exactly once, and then dispatched purely on
  its summand.
- Every other row `k` becomes row `τ k`, with its jumps relabeled the same
  way. Exits keep their ordinals.

`Flat.expand` is the relabeling. Repeating the split down to `unit` gives
one `unit` row per concrete state of a finite enumeration.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA

universe u

variable {Φ : Type u} {n n₂ exits : Nat}

/-- The pure dispatch on a summand, read at the newest slot. -/
def dispatchLR (jL jR : Fin n₂) {m : Nat} : Flat Φ (n₂ + exits) (m + 1) :=
  .case (.bv 0) (.br (Fin.castAdd exits jL) (.bv 0)) (.br (Fin.castAdd exits jR) (.bv 0))

/-- **Expand row `j`** into `jL`, `jR`; relabel the other rows by `τ`. -/
def Flat.expand (j : Fin n) (τ : Fin n → Fin n₂) (jL jR : Fin n₂) :
    {m : Nat} → Flat Φ (n + exits) m → Flat Φ (n₂ + exits) m
  | _, .br i a =>
      if h : i.val < n then
        (if i.val = j.val then .let₁ a (dispatchLR jL jR)
          else .br (Fin.castAdd exits (τ ⟨i.val, h⟩)) a)
      else .br ⟨n₂ + (i.val - n), by omega⟩ a
  | _, .let₁ a b => .let₁ a (expand j τ jL jR b)
  | _, .let₂ a b => .let₂ a (expand j τ jL jR b)
  | _, .case e l r => .case e (expand j τ jL jR l) (expand j τ jL jR r)

/-- Replace a block's row by a different flat code, keeping the rest. -/
def FiniteCFG.setBlock {blocks exits : Nat} (g : FiniteCFG Φ blocks exits 0) (k : Fin blocks)
    (b : Flat Φ (blocks + exits) 1) : FiniteCFG Φ blocks exits 0 :=
  ⟨g.entry, fun i => if i = k then b else g.block i⟩

end Silmaril.Isotope.LambdaSSA

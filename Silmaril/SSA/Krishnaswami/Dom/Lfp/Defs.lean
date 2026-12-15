module

public import Mathlib.Order.OmegaCompletePartialOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/Lfp.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Least fixed points in an ω-complete partial order with a least element

`lfp F` is the least upper bound of `⊥ ≤ F ⊥ ≤ F (F ⊥) ≤ …`.  For an ω-continuous `F` it is
the least fixed point (`lfp_fix`, `lfp_le`), and a property of the form `u · ≤ b`, with `u`
ω-continuous, is proved of it by induction on the iterates (`lfp_induct`).  `lfp_fusion` is
the consequence that the laws of iteration use: a strict ω-continuous `u` with `u ∘ F = G ∘ u`
takes `lfp F` to `lfp G`.
-/

@[expose] public section

namespace SSA.Dom

open OmegaCompletePartialOrder

variable {α β : Type*} [OmegaCompletePartialOrder α] [OrderBot α]
  [OmegaCompletePartialOrder β] [OrderBot β]

/-- The chain of iterates of a monotone function, from `⊥`. -/
def iterChain (F : α → α) (hF : Monotone F) : Chain α :=
  fixedPoints.iterateChain ⟨F, hF⟩ ⊥ bot_le

theorem iterChain_zero (F : α → α) (hF : Monotone F) : iterChain F hF 0 = ⊥ := rfl

theorem iterChain_succ (F : α → α) (hF : Monotone F) (n : ℕ) :
    iterChain F hF (n + 1) = F (iterChain F hF n) :=
  Function.iterate_succ_apply' ..

open Classical in
/-- The least upper bound of the iterates of `F` from `⊥`.  It is `⊥` if `F` is not
monotone. -/
noncomputable def lfp (F : α → α) : α :=
  if h : Monotone F then ωSup (iterChain F h) else ⊥

theorem lfp_eq (F : α → α) (hF : Monotone F) : lfp F = ωSup (iterChain F hF) := by
  simp [lfp, hF]

end SSA.Dom

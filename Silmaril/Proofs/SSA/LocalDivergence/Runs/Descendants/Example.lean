module

public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Thms
public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms

/-!
# A single-round certificate for a permanently detached sender

Independent example for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), at
`d92c7ea60350d4e818fe68f39d23bc43f1a14b41`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget.Child

open Nom SepAlg Pool UniformSwap.Contact.Descendants
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

variable {Z : Type} [Nominal ℕ Z] (J : Set (Input ℕ × Owned)) (sc : Finset ℕ) (τ : Input ℕ → Z)

namespace Proofs

/-- Ignore the projection and track the source input names themselves. -/
theorem rank : Rank (model ℕ).Mt (thr ℕ).sem sc source τ J
    (fun z => z.1.elim (fun _ => 1) (fun _ => 0) : _ → ℕ) (fun z => supp z.1) where
  private_mem _ _ := Finset.sdiff_subset
  bound _ _ := Finset.subset_union_right.trans Finset.subset_union_left
  rename := by rintro ⟨s | i, p⟩ _ π _ <;> exact le_rfl
  step := by
    rintro ⟨s | i, p⟩ _ ⟨y, r⟩ h
    · cases y with
      | inl u => exact .inr ⟨le_rfl, supp_subset fun _ _ => rfl⟩
      | inr u => exact .inl Nat.zero_lt_one
    have same : Tree.bind (source (.inr i)) (Tree.rmap (fun _ => .inr i)) = source (.inr i) := by
      erw [source, parent, flip, Tree.bind_node]
      refine congrArg _ (funext ?_)
      rintro (_ | _) <;> exact Tree.ret_bind _ _
    have eq : Sum.inr i = y := h.fixed _ same
    subst y
    exact .inr ⟨le_rfl, subset_rfl⟩

end Proofs
end SSA.Designated.SC.Std.LockBudget.Child

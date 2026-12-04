module

public import Silmaril.Prelude.NTokens.Equiv.Defs
import Silmaril.Prelude.NTokens.Thms
import Silmaril.Prelude.NTree.Thms
import Init.Data.List.Lemmas
import Init.Omega

/-! Proof helpers for `Silmaril.NTokens.Equiv`.  Imported (non-publicly) by
    `Silmaril.Prelude.NTokens.Equiv.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.NTokens.Equiv

open Silmaril Silmaril.NTokens Silmaril.NTree

universe u
variable {τ : Type u}

-- ---------------------------------------------------------------------------
-- Sum of a list of ones (shared helper)
-- ---------------------------------------------------------------------------

/-- `(List.replicate n 1).sum = n`. -/
private theorem replicate_one_sum (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => simp [List.replicate]
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

-- ---------------------------------------------------------------------------
-- toListChildren of a mapped list of singleton leaves
-- ---------------------------------------------------------------------------

/-- Expanding tokens as singleton leaves then re-collecting yields the original list. -/
theorem toListChildren_map_singleLeaf (toks : List τ) :
    NTree.toListChildren (fun tok => [tok]) (toks.map NTree.leaf) = toks := by
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
    simp only [List.map_cons, NTree.toListChildren_cons_eq, NTree.toList_leaf_eq,
               List.singleton_append]
    rw [ih]

-- ---------------------------------------------------------------------------
-- Main normal-form lemmas
-- ---------------------------------------------------------------------------

/-- `normalize t` is always well-formed. -/
theorem normalize_wf (t : NTokens τ) : (NTokens.normalize t).wf = true := by
  unfold NTokens.normalize
  rw [NTokens.wf_branch]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_map, List.length_replicate]
  · exact replicate_one_sum _
  · generalize t.toList = toks
    induction toks with
    | nil => rfl
    | cons tok rest ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, NTree.wfChildren_cons]
      exact ⟨rfl, rfl, ih⟩

/-- `toList (normalize t) = toList t`.

    Holds by definitional reduction: `normalize t` is a flat branch, `toList` unfolds to
    `toListChildren (fun tok => [tok])`, and each singleton leaf contributes exactly its token. -/
theorem normalize_toList_eq (t : NTokens τ) : (NTokens.normalize t).toList = t.toList :=
  toListChildren_map_singleLeaf t.toList

/-- `normalize a = normalize b ↔ a.toList = b.toList`.

    The ← direction is immediate from the definition (normalize only reads `toList`).
    The → direction uses `normalize_toList_eq` to cancel normalize on both sides. -/
theorem normalize_eq_iff (a b : NTokens τ) :
    NTokens.normalize a = NTokens.normalize b ↔ a.toList = b.toList := by
  constructor
  · intro h
    have := congrArg NTokens.toList h
    rwa [normalize_toList_eq, normalize_toList_eq] at this
  · intro h
    unfold NTokens.normalize
    rw [h]

end Silmaril.Proofs.Prelude.NTokens.Equiv

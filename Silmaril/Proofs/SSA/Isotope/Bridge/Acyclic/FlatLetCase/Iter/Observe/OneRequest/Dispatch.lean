module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs

/-! # Proofs: the compiled dispatch does not read its extra slots

`dispatchG Ls code (k + 1)` is `dispatchG Ls code k` with one more unused
slot, for the graph's own block codes. In particular the loop body under the
entry case (`k = 1`) is the closed-over body at `k = 0` under one binder. -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm

universe u

variable {Φ : Type u}

/-- Insert one slot at position `p`. -/
def ins {n : Nat} (p : Nat) (i : Fin n) : Fin (n + 1) :=
  ⟨if i.val < p then i.val else i.val + 1, by split <;> omega⟩

theorem up_ins {n : Nat} (p : Nat) : ∀ i : Fin (n + 1), ITm.up (ins p) i = ins (p + 1) i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Fin.ext
    simp [ITm.up, ins]
  · apply Fin.ext
    simp only [ITm.up, Fin.cases_succ, Fin.val_succ, ins, Fin.val_succ]
    split <;> split <;> omega

/-- `underIter k` as one renaming. -/
def skipMap {c : Nat} (k : Nat) (i : Fin (c + 1)) : Fin (c + k + 1) :=
  ⟨if i.val = 0 then 0 else i.val + k, by split <;> omega⟩

theorem underBinder_eq_ins {n : Nat} (t : ITm Empty Φ (n + 1)) : ITm.underBinder t = ITm.rename (ins 1) t := by
  refine ITm.rename_congr (fun i => ?_) t
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Fin.ext
    simp [ins]
  · apply Fin.ext
    simp [ins]

theorem underIter_eq {c : Nat} : ∀ (k : Nat) (t : ITm Empty Φ (c + 1)),
    underIter k t = ITm.rename (skipMap k) t
  | 0, t => by
    rw [underIter]
    refine (ITm.rename_id t).symm.trans (ITm.rename_congr (fun i => ?_) t)
    apply Fin.ext
    simp only [skipMap]
    split <;> omega
  | k + 1, t => by
    rw [underIter, underIter_eq k t, underBinder_eq_ins, ITm.rename_comp]
    refine ITm.rename_congr (fun i => ?_) t
    apply Fin.ext
    simp only [skipMap, ins]
    split <;> split <;> omega

theorem rename_ins_underIter {c : Nat} (k p : Nat) (hp : 1 ≤ p) (hk : p ≤ k + 1) (t : ITm Empty Φ (c + 1)) :
    ITm.rename (ins p) (underIter k t) = underIter (k + 1) t := by
  rw [underIter_eq, underIter_eq, ITm.rename_comp]
  refine ITm.rename_congr (fun i => ?_) t
  apply Fin.ext
  simp only [skipMap, ins]
  split <;> split <;> omega

section Graph

variable {τ : Type u} [TypeFormers τ] [HasTy Φ τ]

omit [TypeFormers τ] [HasTy Φ τ] in
theorem rename_ins_dispatchG {c : Nat} : ∀ (Ls : List τ)
    (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)),
    (∀ i h k p, 1 ≤ p → p ≤ k + 1 → ITm.rename (ins p) (code i h k) = code i h (k + 1)) →
    ∀ k p, 1 ≤ p → p ≤ k + 1 → ITm.rename (ins p) (dispatchG Ls code k) = dispatchG Ls code (k + 1)
  | [], _, _, k, p, hp, _ => by
    simp only [dispatchG, ITm.rename]
    congr
    apply Fin.ext
    simp [ins]
    omega
  | _ :: Ls, code, hc, k, p, hp, hk => by
    simp only [dispatchG, ITm.rename]
    have e₀ : ITm.rename (ins p) (.bv 0 : ITm Empty Φ (c + k + 1)) = .bv 0 := by
      simp only [ITm.rename]
      congr
      apply Fin.ext
      simp [ins]
      omega
    simp only [ITm.rename] at e₀
    rw [e₀, ITm.rename_congr (up_ins p), ITm.rename_congr (up_ins p)]
    rw [hc 0 (by simp) (k + 1) (p + 1) (by omega) (by omega)]
    rw [rename_ins_dispatchG Ls (fun i h => code (i + 1) (by simpa using h))
      (fun i h k p hp hk => hc (i + 1) _ k p hp hk) (k + 1) (p + 1) (by omega) (by omega)]

variable {blocks exits c : Nat}

omit [TypeFormers τ] [HasTy Φ τ] in
/-- **The loop body under the entry case is the closed-over body under one
binder**, for every graph: the `hbody` premise of `graphTm_equiv_iter`. -/
theorem dispatchG_graph_succ (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) :
    dispatchG (List.ofFn R) (graphCode g R) 1 = ITm.underBinder (dispatchG (List.ofFn R) (graphCode g R) 0) := by
  rw [underBinder_eq_ins]
  refine (rename_ins_dispatchG (List.ofFn R) (graphCode g R) (fun i h k p hp hk => ?_) 0 1 le_rfl le_rfl).symm
  exact rename_ins_underIter k p hp hk _

end Graph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

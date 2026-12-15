module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open OmegaCompletePartialOrder

variable {Act : Type u} (R : Act → Type u) {X Y Z : Type u}

namespace Raw

variable {R}

theorem proof_node_wf (a : Act) {κ : R a → Raw R X} (hκ : ∀ r, Wf (κ r)) : Wf (node a κ) := by
  intro p s hd
  cases p with
  | nil =>
    by_cases h : s.1 = a
    · simp [node, h]
    · simp [node, h] at hd
  | cons s₀ p =>
    by_cases h : s₀.1 = a
    · simp only [List.cons_append, node, h, dite_true] at hd ⊢
      exact hκ _ p s hd
    · simp [node, h] at hd

theorem proof_bind_node (k : X → Raw R Y) (a : Act) (κ : R a → Raw R X) (p : Path R) :
    bind k p (node a κ) = node a (fun r q => bind k q (κ r)) p := by
  cases p with
  | nil => simp [bind, node]
  | cons s p =>
    by_cases h : s.1 = a
    · have hc : child (node a κ) s = κ (h ▸ s.2) := by
        funext q; simp [child, node, h]
      simp [bind, node, h, hc]
    · have hc : child (node a κ) s = fun _ => Part.none := by
        funext q; simp [child, node, h]
      simp [bind, node, h, hc, bind_none]

end Raw

end SSA

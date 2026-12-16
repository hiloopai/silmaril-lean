module

public import Silmaril.SSA.ConcurrentMorphisms.Reduction.Defs

/-! Replay environment moves and retain the names made by paired steps. -/

public section

namespace SSA.ConcurrentMorphisms.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 S W} {N : Machine 𝔸 T W}
  {s D : Finset 𝔸} {c : Tree S.R X} {d : Tree T.R X} {h u : W}

theorem replay (r : Reduces M N s c h d u) {E : Env 𝔸 W} {q : E.Q} {ob : AOb 𝔸 W E.Q X}
    (inc : s ⊆ D) (fit : E.Fits h q) (seen : M.AShow E D c h q ob) : N.AShow E D d u q ob := by
  induction r generalizing D q ob with
  | intro rule _ ih =>
    cases rule with
    | done =>
      rcases seen.of_ret with ⟨_, _, rfl, m⟩ | idle
      · exact m.ret _
      · exact idle.show _
    | erase room known steps =>
      rcases seen.of_op_bind with idle | ⟨L, q', w, v, B, x, h', o, m, j, st, j', dis, tail, rfl⟩
      · exact (idle.part room ((known.trans inc).trans Finset.subset_union_left)).show _
      obtain ⟨rfl, next⟩ := steps _ _ _ _ (dis.mono_right (inc.trans Finset.subset_union_left))
        ⟨w, v, j, st, j'⟩
      rw [Finset.union_empty] at tail
      exact (m.part room (m.disjoint.mono_right (known.trans inc))).show
        (ih _ _ _ _ _ next (inc.trans Finset.subset_union_left) ⟨v, j'⟩ tail)
    | pair room known support steps =>
      rcases seen.of_op_bind with idle | ⟨L, q', w, v, B, x, h', o, m, j, st, j', dis, tail, rfl⟩
      · exact (idle.part room ((known.trans inc).trans Finset.subset_union_left)).show _
      have sub := inc.trans (Finset.subset_union_left (s₂ := L))
      obtain ⟨y, u', ⟨w₀, v₀, j₀, st₀, j₀'⟩, next⟩ := steps _ _ _ _ (dis.mono_right sub) ⟨w, v, j, st, j'⟩
      exact AShow.op_bind support (m.part room (m.disjoint.mono_right (known.trans inc)))
        j₀ st₀ j₀' dis (dis.mono_right sub)
        (ih _ _ _ _ _ next (Finset.union_subset_union sub (Finset.Subset.refl B)) ⟨v, j'⟩ tail)
    | insert support steps =>
      obtain ⟨y, u', ⟨_, _, j, st, j'⟩, next⟩ := steps (E.frame q) fit
      have tail := ih _ _ _ _ _ next inc fit seen
      rw [← AOb.pre_empty ob]
      refine AShow.op_bind support (.refl D q) j st j' (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) ?_
      simpa only [Finset.union_empty] using tail

end SSA.ConcurrentMorphisms.Proofs

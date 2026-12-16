module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongCov.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}

theorem ARuns.proof_of_ret {D : Finset 𝔸} {c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {z : X} (r : M.ARuns E D (Tree.ret z) h q B N c' h' q') :
    c' = Tree.ret z ∧ h' = h ∧ B = ∅ := by
  generalize ht : (Tree.ret z : Tree S.R X) = t at r
  induction r with
  | refl D c h q => exact ⟨rfl, rfl, rfl⟩
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_ret hs).elim
  | move _ _ _ _ _ ih => exact ih ht

theorem proof_asys_ret {Y : Type u} [Nominal 𝔸 Y] (z : X) (t : Tree S.R Y) :
    Sys.Sim (M.asys E) (M.asys E) (fun (s : Finset 𝔸 × Tree S.R X × W × E.Q)
      (s' : Finset 𝔸 × Tree S.R Y × W × E.Q) =>
      s.2.1 = Tree.ret z ∧ s' = (s.1, t, s.2.2.1, s.2.2.2)) where
  step := by
    rintro s _ s₁ ⟨hc, rfl⟩ hs
    obtain ⟨w, B, w', hj, hst, -⟩ := asys_step_iff.1 hs
    rw [hc] at hst
    exact (M.not_step_ret hst).elim
  move := by
    rintro s _ b s₁ ⟨hc, rfl⟩ hm
    obtain ⟨N, w, hmv, hj, hdis, hdh, hD, hc', hh⟩ := asys_move_iff.1 hm
    exact ⟨b, (s₁.1, t, s₁.2.2.1, s₁.2.2.2),
      (asys_move_iff (M := M)).2 ⟨N, w, hmv, hj, hdis, hdh, hD, rfl, hh⟩, id, hc'.trans hc, rfl⟩
  bot := by
    rintro s _ ⟨hc, rfl⟩ (hb : s.2.1 = ⊥)
    exact (Tree.bot_ne_ret z (hb.symm.trans hc)).elim

theorem ReachesAv.proof_runs {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    (r : M.ReachesAv D c w c' w') :
    ∀ {D' : Finset 𝔸} (q : (Env.triv 𝔸 W).Q), D' ⊆ D →
      ∃ B, M.ARuns (Env.triv 𝔸 W) D' c w q B ∅ c' w' q := by
  induction r with
  | refl D c w => exact fun q _ => ⟨∅, ARuns.refl _ c w q⟩
  | @step D c c' c'' w w' w'' B N hs hd _ ih =>
    intro D' q hD'
    obtain ⟨B', r⟩ := ih (D' := D' ∪ B) q (Finset.union_subset
      (hD'.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (hs.subset.trans Finset.subset_union_right))
    exact ⟨B ∪ B', ARuns.step (join_emp w) hs.step (join_emp w') (hd.mono_right hD') r⟩

theorem ARuns.proof_reaches_triv {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    {q q' : (Env.triv 𝔸 W).Q} {B N : Finset 𝔸}
    (r : M.ARuns (Env.triv 𝔸 W) D c w q B N c' w' q') : M.Reaches c w c' w' := by
  induction r with
  | refl D c h q => exact Reaches.refl c h
  | step hj hs hj' _ _ ih =>
    obtain rfl := join_func hj (join_emp _)
    obtain rfl := join_func hj' (join_emp _)
    exact Reaches.step hs ih
  | move hm => exact hm.elim

theorem ADiv.proof_diverges_triv {D : Finset 𝔸} {c : Tree S.R X} {w : W}
    {q : (Env.triv 𝔸 W).Q} (hd : M.ADiv (Env.triv 𝔸 W) D c w q) :
    M.Diverges c w := by
  refine ⟨fun c w => ∃ D q, M.ADiv (Env.triv 𝔸 W) D c w q, ⟨D, q, hd⟩, ?_⟩
  rintro c w ⟨D, q, hd⟩
  rcases hd.unfold with h0 | ⟨w₁, B, c', w', h', hj, hs, hj', -, hd'⟩
  · exact Or.inl h0
  · obtain rfl := join_func hj (join_emp _)
    obtain rfl := join_func hj' (join_emp _)
    exact Or.inr ⟨B, c', _, hs, _, q, hd'⟩

end Machine

end SSA

module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Round.Track
import Silmaril.SSA.LocalDivergence.Relay.Before.Thms
import Silmaril.SSA.LocalDivergence.Relay.WorkerPaint.Thms
import Silmaril.SSA.LocalDivergence.Relay.MovePaint.Thms
import Silmaril.SSA.LocalDivergence.Relay.Custody.Thms
import Silmaril.SSA.LocalDivergence.Relay.Challenge.Thms
import Silmaril.SSA.LocalDivergence.Relay.Tail.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolReplace.Thms

/-!
# Replaying each transition at a capacity covering its endpoints

Environment moves keep both their states and their marks.
The pool observations are due to Neel Krishnaswami.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Round

open Nom Pool SepAlg
variable {E : Observer} [MulAction (FinPerm ℤ) E.Q] {e : Entry} {D D' B N : Finset ℤ}
  {σ σ' τ : Config Result} {t u : ℤ} {q q' : E.Q} {m m' : Mark} {b : Bool}
  {v v' : Code Result} {p z : PartR} {n : ℕ}

public theorem replay_step (he : MarkEdge t e m σ u B N m' σ')
    (hs : Step engine sem σ (E.part q) u B N σ') (hf : FitsAt sem σ (E.part q) z)
    (hk : Known E D σ q) (hb : Disjoint B D) (ha : Seats t e σ m)
    (hw : Watching E e D σ q m) (hw' : Watching E e (D ∪ N) σ' q m')
    (hn : 1 ≤ n) (h₁ : m.budget.getD 0 ≤ n) (h₂ : m'.budget.getD 0 ≤ n)
    (hm : Matched t e n σ τ m) :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ (E.part q) u B N' τ' ∧ Matched t e n σ' τ' m' := by
  cases m with
  | ready | chosen | minted =>
    exact he.before (by simp) hs hf hk.pool (hk.env.supp_part le_rfl hk.state) hb ha hm
  | pair w s k l o =>
    obtain ⟨hts, ⟨p, hp, ho⟩, htail, _⟩ := ha
    obtain ⟨hr, ht', hwork⟩ := hm
    cases he with
    | worker he _ =>
      obtain ⟨N', τ', hN, hs', hh, hv, hh'⟩ := he.replay hs hf hk.pool hp ho hr
        (fun h => hwork h _ hp) (hw.2.2.within hn h₁) (hw'.2.2.within hn h₂)
      exact ⟨N', τ', hN, hs', hh, tail_keep ht' (hh' _ hts), hv⟩
    | parent he =>
      obtain ⟨a, ha⟩ := htail
      obtain ⟨a', ha'⟩ := ht'
      have hc := ho.custody hf hp
      have hh := hr.pool t
      rw [ha, ha'] at hh
      have : a' = paint w.id (.inl n) a := Option.some.inj hh
      subst a'
      obtain ⟨N', τ', hs', hN, he', hr'⟩ := he.replay hr hk.pool hw.1.wire hc.env ha
        (hc.other ha hts) ha' hs
      exact ⟨N', τ', hN, hs', hr', he'.next, fun h r hsr =>
        (he'.other hts.symm).trans (hwork h r ((he.other hts.symm).symm.trans hsr))⟩

public theorem known_union (hk : Known E D σ q) (hf : FitsAt sem σ (E.part q) z) :
    D ∪ N ∪ supp z.1 = D ∪ N :=
  Finset.union_eq_left.mpr ((hk.supp_whole hf).trans Finset.subset_union_left)

private theorem pending_move (ht : σ.pool.val t = some (v, p))
    (hk : Known E D σ q) (hk' : Known E D (σ.setThr t v' p) q)
    (hg' : Good engine sem D (σ.setThr t v' p) (E.part q))
    (hm : (sys engine sem E).move (D, σ, q) b (D', σ', q')) :
    (sys engine sem E).move (D, σ.setThr t v' p, q) b (D', σ'.setThr t v' p, q') := by
  cases hm with
  | mk hf he hv hf' hd =>
    obtain ⟨_, hF⟩ := hg'.fits
    have ht' := hv.pool_eq.symm ▸ ht
    obtain ⟨_, _, _, hu⟩ := replace_start ht' hf'
    have hd' := Disjoint.mono_right Finset.subset_union_left hd
    rw [← Finset.union_eq_left.mpr (hk'.supp_whole hF)] at hd'
    have h := EMove.mk (D := D) (mv := fun a B N l a' => E.move a B N l b a')
      hF he (hv.setThr (FMap.mem_dom_of_eq_some ht) v' p) (hu v').2 hd'
    rw [known_union hk hf, ← known_union hk' hF]
    exact h

public theorem replay_move (hm : (sys engine sem E).move (D, σ, q) b (D', σ', q'))
    (hk : Known E D σ q) (hk' : Known E D τ q) (hg' : Good engine sem D τ (E.part q))
    (ha : Seats t e σ m) (hr : Matched t e n σ τ m) :
    ∃ τ', (sys engine sem E).move (D, τ, q) b (D', τ', q') ∧ Matched t e n σ' τ' m := by
  have hpool := (move_pool hm).1
  have hfit : Fits sem σ (E.part q) ∧ Fits sem σ' (E.part q') := by
    cases hm with | mk hf _ _ hf' _ => exact ⟨⟨_, hf⟩, hf'⟩
  obtain ⟨⟨_, hf⟩, ⟨_, hf'⟩⟩ := hfit
  obtain ⟨_, ht⟩ := hg'.fits
  cases m with
  | ready | chosen =>
    obtain ⟨p, hp, rfl⟩ := hr
    exact ⟨_, pending_move hp hk hk' hg' hm, p, hpool.symm ▸ hp, rfl⟩
  | minted w =>
    obtain ⟨p, ⟨hp, _⟩, hc⟩ := ha
    obtain ⟨τ', hmv, hh, hτ⟩ := hr.1.emove (seal_custody hc hf hp).env
      (seal_custody hc hf' (hpool.symm ▸ hp)).env hm ht.good
    refine ⟨τ', hmv, hh, ?_⟩
    rw [hτ, hpool]
    exact hr.2
  | pair w s k l o =>
    obtain ⟨_, ⟨p, hp, ho⟩, _⟩ := ha
    obtain ⟨τ', hmv, hh, hτ⟩ := hr.1.emove (ho.custody hf hp).env
      (ho.custody hf' (hpool.symm ▸ hp)).env hm ht.good
    refine ⟨τ', hmv, hh, tail_keep hr.2.1 (by rw [hτ]), ?_⟩
    rw [hτ, hpool]
    exact hr.2.2

end SSA.LocalDivergence.Relay.Proofs.Round

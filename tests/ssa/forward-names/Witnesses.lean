module

import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms
import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdEnvLem.Thms

/-! Independent controls on Neel Krishnaswami's revisions. The fork is his example.
The join is an independent variant of his private-token objection. -/

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

namespace OldMake

attribute [local instance] unitWorld unitSep partSep tokSep

theorem noKeys :
    ¬ V086d6bf5.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩
      (start old) (D, rd, q old) lazyStart := by
  intro h
  have hk : 1 ∈ rd.pool.dom := Finset.mem_singleton_self _
  have ht := Finset.disjoint_left.mp h.keyFree
  exact ht (by simp only [Finset.mem_union]; exact .inl (.inl (.inl (.inl (.inl (.inl hk))))))
    (Finset.mem_singleton_self 1)

theorem noStandIns :
    ¬ V96c4f21a.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩
      (start old) (D, rd, q old) lazyStart := fun h => noKeys { h with }

theorem cleanStart :
    V96c4f21a.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩
      (start (LibSt.noFree old)) (D, rd, q (LibSt.noFree old)) (D, rd, .inl (start (LibSt.noFree old))) := by
  have h := related
  rcases h.phase with ⟨_, g, sn, hx, _, hp⟩ | ⟨hne, _⟩
  · have hg : (emp : P) = g := congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.prod hx
    have hs : D = sn := congrArg SSA.V2a3fbcd1.SC.Pool.LzSt.seen hx
    subst g
    subst sn
    have hq : Known realEnv D rd (q (LibSt.noFree old)) :=
      ⟨h.knownR.env, h.knownR.pool, supports_pair (fun π _ => cfg0_smul π)
        (supports_pair (fun π _ => NomSepAlg.smul_emp π) hp.seen.2.2.1)⟩
    apply V96c4f21a.SC.Pool.fwdAt_start_at
    · exact h.fixG
    · exact ⟨D, Finset.Subset.refl _, hq.pool, hq.state, fun _ ha => ha⟩
    · exact h.gKnown
    · exact (one_smul _ _).symm
    · exact h.round
    · rw [one_smul]
    · exact (stripTok_empty _).symm
    · exact hp
    · exact one_smul _ _
    · obtain ⟨s, hb, he, _⟩ := h.libFree
      exact ⟨s, hb, he, Finset.disjoint_empty_right _⟩
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_right _
    · exact fun _ _ => Finset.disjoint_empty_right _
    · exact Finset.empty_subset _
    · exact hp.known
    · exact hq
    · exact h.fitR
    · exact h.fitR
  · exact (hne rfl).elim

theorem cleanKeys :
    V086d6bf5.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩
      (start (LibSt.noFree old)) (D, rd, q (LibSt.noFree old)) (D, rd, .inl (start (LibSt.noFree old))) :=
  { cleanStart with }

/-- The five other additions hold at the original fork state. -/
theorem otherFields :
    (∀ i ∈ rd.slots, Disjoint (tkn (rd.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown (start old)) i)) old.free) ∧
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part old)) (start old).priv ∧
    old.free ⊆ (start old).seen ∧ Disjoint old.free (start old).wait ∧
    ((q old).1.pool ≠ FMap.empty → Disjoint (∅ : Finset ℕ) old.free) := by
  have hempty (i : Slot ℕ) : rd.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown (start old)) i = emp := by
    rw [SSA.Ve2a996fe.SC.Pool.LzSt.shown_start]
    cases i with
    | thr a => by_cases h : a = 1 <;> simp [rd, one, Cfg.one, Cfg.part, h]
    | tok a => exact Cfg.part_tok_none rfl
    | _ => rfl
  refine ⟨?_, Finset.disjoint_empty_right _, ?_, Finset.disjoint_empty_right _,
    fun _ => Finset.disjoint_empty_left _⟩
  · intro i _
    rw [hempty, tkn_emp]
    exact Finset.disjoint_empty_left _
  · change ({1} : Finset ℕ) ⊆ D
    simp [D]

end OldMake

namespace AfterNode

open OldMake (M sem Rs own d D)
attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

theorem noKeys :
    ¬ V086d6bf5.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left :=
  fun h => excluded h.privTk

theorem noStandIns :
    ¬ V96c4f21a.SC.Pool.FwdAt M sem E own D Rs F id d 1 [] ⟨∅⟩ x (D, real, q handle) left :=
  fun h => excluded h.privTk

/-- At the join the free set is empty, so the other five additions hold. -/
theorem otherFields :
    Disjoint (left.2.1.pool.dom ∪ left.2.1.out.dom ∪ left.2.1.lk.dom ∪ left.2.1.th.dom ∪
      x.pool.pool.dom ∪ x.pool.out.dom ∪ x.priv) x.env.free ∧
    (∀ i ∈ left.2.1.slots, Disjoint (tkn (left.2.1.part (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) i)) x.env.free) ∧
    x.env.free ⊆ x.seen ∧ Disjoint x.env.free x.wait ∧
    ((q handle).1.pool ≠ FMap.empty → Disjoint (∅ : Finset ℕ) x.env.free) :=
  ⟨Finset.disjoint_empty_right _, fun _ _ => Finset.disjoint_empty_right _,
    Finset.empty_subset _, Finset.disjoint_empty_left _, fun _ => Finset.disjoint_empty_right _⟩

end AfterNode
end
end SSA.Vf0941925.SC.Pool

module

public import Silmaril.SSA.CASWinners.Ownership.Thms

public section
namespace SSA.CASWinners.Proofs

open Nom RAV RAV.Atomic SepAlg CASOutcomes
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml} {l c : A}

theorem exclusive_snapshot (S : FlipSem sem app) (sep : l ≠ c) :
    ∃ V U m₀ m, Step l (.num 0) (.num 1) V m₀ (.inr .unit) U m ∧ V.ts l < U.ts l ∧
      Owns sem app (S.fam c) (bitAt Fam Fml c) 1 l V m ∧
      Step l (.num 1) (.num 0) V m (.inl (.num 0)) V m ∧
      (∃ W m', Step l (.num 1) (.num 0) V m (.inr .unit) W m') ∧
      MustWrite l (.num 1) (.num 0) U m := by
  let V := (RA.View.pt c 1).set l 1
  have vl : V.ts l = 1 := RA.View.set_ts_self ..
  have vc : V.ts c = 1 := by simp [V, RA.View.set_ts_ne _ _ sep.symm]
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, V)
  let U := casVw l V h.last h.lastTs
  let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, U)
  have t : h.lastTs = 1 := Hist.lastTs_one ..
  have first : H.firstTs = 1 := (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).trans (Hist.firstTs_one ..)
  have last : H.lastVal = .num 1 := Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)
  have seen : H.lastTs ≤ U.ts l := by
    rw [show H.lastTs = h.lastTs + 1 from Hist.lastTs_add _ _ (Nat.lt_succ_self _)]
    unfold U
    rw [casVw_ts_self]
    exact le_max_right _ _
  let payload := Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt c 1)
  let r := hpt Fam Fml c payload
  have bit : r ∈ bitAt Fam Fml c V := by
    refine ⟨.num 0, .inl rfl, payload, Hist.lastVal_one .., ?_, ?_, rfl⟩
    · simp only [payload, Hist.lastVw_one]
      intro k
      by_cases eq : k = c
      · subst k; simp [vc]
      · rw [RA.View.pt_ts_ne _ eq]; exact Nat.zero_le _
    · simp [vc, payload]
  let a := acell Fml l (ACell.full (S.fam c) 1)
  let p : APart A Fam Fml := ((a.1.1.insert c ⟨payload⟩, a.1.2), a.2)
  let x := hpt Fam Fml l H
  let m₀ := p.1.1.insert l ⟨h⟩
  let m := p.1.1.insert l ⟨H⟩
  let z : APart A Fam Fml := ((m, p.1.2), p.2)
  have e : m.val l = some ⟨H⟩ := FMap.val_insert_self ..
  have e₀ : m₀.val l = some ⟨h⟩ := FMap.val_insert_self ..
  have hc : h.Chain := Hist.chain_one 1 Nat.zero_lt_one _
  have chain : H.Chain := hc.add_succ _
  have ok : AtOk sem app l (S.fam c) H emp x := by
    refine ⟨join_emp _, chain, ?_, ?_, S.fam_precise c⟩
    · rw [last, (S.lock c).held]; rfl
    · intro u msg he
      by_cases eq : u = h.lastTs + 1
      · subst u
        rw [show H.msg _ = _ from Hist.add_msg_self ..] at he
        cases Option.some.inj he
        exact ⟨U, emp, by rw [(S.lock c).held]; rfl⟩
      rw [show H.msg u = _ from Hist.add_msg_ne _ _ _ eq] at he
      have pos := Hist.pos_of_msg (show h.msg u ≠ none by rw [he]; exact Option.some_ne_none _)
      have old := (Hist.Reads.eq_last (show h.Reads 1 u msg from ⟨he, .inl pos⟩) t.le).2
      rw [old, show h.last = _ from Hist.last_one ..]
      exact ⟨V, r, by rw [(S.lock c).free]; exact bit⟩
  have own : Owns sem app (S.fam c) (bitAt Fam Fml c) 1 l V m := by
    refine ⟨p, x, emp, x, z, ⟨a, r, ?_, ⟨_, rfl, rfl, vl.ge, rfl⟩, bit⟩, ?_, join_emp _, ?_, rfl⟩
    · exact join_hpt_of_not_mem payload (by simp [a, acell])
    · refine ⟨{l}, fun _ => x, BigJoin.singleton _ _, ?_, ?_⟩
      · intro k hk; have kl := Finset.mem_singleton.1 hk; subst k
        exact ⟨_, H, emp, ok, by rw [first]; exact FMap.val_single_self ..⟩
      · exact fun k hk => FMap.val_single_of_ne (fun eq => hk (Finset.mem_singleton.2 eq)) _
    · exact join_hpt_of_not_mem H (by simp [p, a, acell, sep])
  have read : H.Reads (V.ts l) h.lastTs (.num 0, V) := by
    refine ⟨?_, .inl (vl.trans t.symm).le⟩
    unfold H
    rw [Hist.add_msg_ne _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), h.msg_lastTs,
      show h.last = _ from Hist.last_one ..]
  have inc : V.ts l < U.ts l := by
    rw [vl, ← t]
    exact lt_of_lt_of_le (by unfold H; rw [Hist.lastTs_add _ _ (Nat.lt_succ_self _)]; omega) seen
  refine ⟨V, U, m₀, m, ?_, inc, own, ?_, ?_, ?_⟩
  · refine (success_iff e₀ hc).2 ⟨by simp [vl, h], Hist.lastVal_one .., rfl, ?_⟩
    simp [m₀, m, H, FMap.insert_insert]
  · exact (mismatch_iff e).2 ⟨by simp [first, vl], by simp, rfl, _, _, read,
      (RA.View.sup_eq_left le_rfl).symm⟩
  · exact ⟨_, _, (success_iff e chain).2 ⟨by simp [first, vl], last, rfl, rfl⟩⟩
  · exact (mustWrite_iff e chain).2 ⟨H.firstTs_le_lastTs.trans seen, last, last ▸ past_of_last seen⟩

end SSA.CASWinners.Proofs

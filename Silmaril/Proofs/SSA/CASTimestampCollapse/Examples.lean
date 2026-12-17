module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Peer
import Silmaril.Proofs.SSA.CASTimestampCollapse.Prefix

/-! Before and after fork in Neel Krishnaswami's RA scheduler. -/

public section
namespace SSA.CASTimestampCollapse.Proofs.Tests

open Nom RAV CASViewRefinement CASTimestampCollapse.Examples

/-- At a genuinely reachable input the ignored CAS succeeds and the child
can finish. Putting the same CAS inside the fork permits a fault. -/
theorem fork_timing :
    ∃ l : ℕ,
      let V := RA.View.pt l 1
      let W := RA.View.pt l 2
      let m := initial l
      let n := m.insert l ⟨CASDiscard.history l (.num 0) (.num 0)⟩
      (∀ body ∈ [direct, early, late], RPoolStep (Atomic.mach ℕ)
        (start (Examples.allocate body) RA.View.zero) FMap.empty {l} (start (body l) V) m) ∧
      Clocked (Views.init V) m ∧ CASOutcomes.Step l (.num 0) (.num 0) V m (.inr .unit) W n ∧
      ErasedLe (start (early l) V) m (start (direct l) V) m ∧
      (∃ B, RPoolExitsV (Atomic.mach ℕ) (start (early l) V) m B () W n) ∧
      RPoolFaults (Atomic.mach ℕ) (start (late l) V) m := by
  obtain ⟨l, reach⟩ := allocated
  have hc := (Clocked.empty _).step (reach direct (by simp))
  have e : (initial l).val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, RA.View.pt l 1)⟩ :=
    wr_val_self ..
  have hs := CASDiscard.publish (b := .num 0) e
  refine ⟨l, reach, hc, hs, ?_, ?_, late_fault l⟩
  · exact discard_at (direct_fin l) hc.chain e (by simp) (hc.bound l _ e) (direct_safe e (by simp))
  · let j := CASDiscard.history l (.num 0) (.num 0)
    have f : ((initial l).insert l ⟨j⟩).val l = some ⟨j⟩ := FMap.val_insert_self ..
    obtain ⟨B, run⟩ := direct_exits (V := RA.View.pt l 2) f (by simp [j, CASDiscard.history, Hist.lastTs_add])
    exact ⟨B, (discard_exits_iff (direct_fin l)).mpr ⟨_, _, _, hs, run⟩⟩

private theorem allocated_direct_safe :
    ¬ RPoolFaults (Atomic.mach ℕ) (start (Examples.allocate direct) RA.View.zero) FMap.empty := by
  rintro ⟨_, _, reach, fault⟩
  unfold start at reach
  cases reach with
  | refl =>
    cases fault
    all_goals
      obtain ⟨rfl, eq⟩ := tree_init allocated_direct_fin ‹(St.init (Examples.allocate direct)).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    exact ((RAV.step_alloc (.num 0) RA.View.zero FMap.empty).trans_ne (Option.some_ne_none _)) (by assumption)
  | step hs hr =>
    cases hs
    all_goals
      obtain ⟨rfl, eq⟩ := tree_init allocated_direct_fin ‹(St.init (Examples.allocate direct)).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨_, step, mem, sub, _⟩ := ‹(Atomic.mach ℕ).ActStep _ _ _ _ _›
    obtain ⟨_, _, _, _, t, ht, rfl, rfl⟩ := RAV.alloc_mem step mem sub
    exact direct_safe (wr_val_self ..) (by erw [Hist.lastTs_one, RA.View.set_ts_self]) ⟨_, _, hr, fault⟩

theorem interference :
    let c := start (Examples.allocate late) RA.View.zero
    let d := start (Examples.allocate direct) RA.View.zero
    RPoolFaults (Atomic.mach ℕ) c FMap.empty ∧ ¬ RPoolFaults (Atomic.mach ℕ) d FMap.empty ∧
      ¬ Pool.OutLe (observed c FMap.empty) (observed d FMap.empty) := by
  obtain ⟨l, reach⟩ := allocated
  obtain ⟨_, _, hr, fault⟩ := late_fault l
  have bad : RPoolFaults (Atomic.mach ℕ) (start (Examples.allocate late) RA.View.zero) FMap.empty :=
    ⟨_, _, .step (reach late (by simp)) hr, fault⟩
  refine ⟨bad, allocated_direct_safe, ?_⟩
  rintro ⟨_, _, ok, _⟩
  unfold observed outR at ok
  rw [ite_eq_left bad] at ok
  cases ok

end SSA.CASTimestampCollapse.Proofs.Tests

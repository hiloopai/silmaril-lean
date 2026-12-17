module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Closed
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitDeadlock.Thms

/-! Use Krishnaswami's four stages of N3 beside the still observer. -/

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

variable {R : Over M Mem} {F : Type} [Nominal A F] {sem : F → Set (Part A W F)}
  {s : Finset A} {c : Tree (thrSigF A F S).R X} {h : W} {V : RA.View A} {m : Mem}

variable {Post : Finset A → Set (X × Part A W F)}

-- At each stage the main is still live. There are at most three steps,
-- and neither participant is at bottom. So no run exits or diverges.
private theorem n3_empty (shape : Deadlock A S F X c)
    (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) = some ∅ := by
  let t := Classical.arbitrary A
  obtain ⟨_, ⟨f, hj⟩, eh, _⟩ := hc
  have join : Join h (R.erase f) (R.erase m) := eh ▸ R.erase_join (join_comm hj)
  obtain ⟨D, _, hw, _, hr⟩ := ClosedOutcomes.Related.joined R.sc_w1 hv join t
  have start : Stage t 0 (Cfg.closed t c (h, emp)) :=
    ⟨FMap.dom_single _ _, c, _, FMap.val_single_self _ _, shape⟩
  rw [Machine.out, ite_eq_right (hr.excludes_faults R.sc_equivariant)]
  apply congrArg some
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ (⟨B, x, w, exit, _⟩ | ⟨div, _⟩)
  · obtain ⟨_, _, _, _, _, ⟨empty, _, path⟩, _⟩ :=
      (hr.ends R.sc_equivariant R.sc_noInvent hw).mp ⟨B, x, w, exit, rfl⟩
    obtain ⟨_, stage⟩ := Stage.reach path ⟨0, start⟩
    exact Finset.notMem_empty t (empty ▸ stage.mem)
  · obtain ⟨_, _, path, loop⟩ := (hr.divergence R.sc_equivariant).mp div
    obtain ⟨n, stage⟩ := Stage.reach path ⟨0, start⟩
    by_cases small : n ≤ 4
    · exact Stage.not_div (4 - n) n (by omega) _ stage loop
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      exact stage

-- Pool progress gives a *positive* deadlock witness. The history image
-- can be empty only if the original set is empty.
theorem deadlock_only (shape : Deadlock A S F X c)
    (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    outRPlus R.MR (St.init (Tree.forget c), Views.init V) m = some {none} := by
  have empty := n3_empty shape hv hc
  have only := (DeadlockOutcomes.legacy_empty_iff R.sc_equivariant R.sc_noInvent).mp empty
  have blocked : .deadlock ∈ DeadlockOutcomes.outcomes M.withSched (run (St.init (Tree.forget c)))
      (R.erase m) := by
    rw [DeadlockOutcomes.outcomes_run R.sc_equivariant, only]
    exact Set.mem_singleton _
  have dead := (ClosedOver.deadlocks_iff hv hc).mpr blocked
  have image := (ClosedOver.outR_erase hv hc).trans empty
  obtain ⟨O, raw, eq⟩ := Option.map_eq_some_iff.mp image
  have noRuns : O = ∅ := Set.image_eq_empty.mp eq
  simp [outRPlus, withDeadlock, raw, noRuns, dead]

end SSA.Refinement.ClosedOverPlus.Proofs

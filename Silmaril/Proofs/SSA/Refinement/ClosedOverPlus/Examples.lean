module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Deadlock
public import Silmaril.SSA.Refinement.ClosedOverPlus.Switch
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms
public import Silmaril.SSA.Refinement.ClosedOver.Examples

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Designated.Ref Designated.SC.Std RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem n3 (V : RA.View A) (m : RAV.Mem A) :
    outRPlus (overT A).MR (St.init (Tree.forget ((dlProg (𝔸 := A)).den ())), Views.init V) m =
      some {none} := by
  let q : LPart A (Heap A) (thr A).Fml := ((emp, emp), Obs.obs ⊤ ∅)
  have typed := (SSA.RunOrder.SC.Std.n3 (𝔸 := A)).1
  have safe := (SSA.RunOrder.Ref.CDerOn.valid_std Std.equivariantD16 Std.noInventD16 Heap.w1
    Std.localActD16 specs_valid (eff_actValid A) (fun h => h.1 rfl) (fun h => h.2 rfl) typed).1
  have hv := cValidReg_validRuns safe PUnit.unit q ⟨rfl, rfl⟩
    (supp (PUnit.unit : (model A).env []) ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  exact deadlock_only (dlProg_deadlock PUnit.unit) hv ((overT A).curAt_emp V m)

-- Extend Krishnaswami's proof of Pool.out_sched_ret in SC/Thread/UnitOut.
-- The main is done and there is no pool step out of the initial state.
private theorem ret {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {X W : Type} [Nominal A X] [NomSepAlg A W] {M : Machine A S W}
    (he : M.Equivariant) (h0 : ∀ a w, M.step a w ≠ some ∅) (x : X) (w : W) :
    M.withSched.outPlus (run (St.init (Tree.ret x : Tree (thrSig A S).R X))) w =
      some {some (some (Res.mk ∅ (x, w)))} := by
  let c : Tree (thrSig A S).R X := Tree.ret x
  have sup : HasSupp c := ⟨supp x, fun π hπ => by unfold c; rw [Tree.smul_ret, supp_supports x π hπ]⟩
  have done : (St.init c).Done x := St.done_iff.mpr ⟨St.tree_init_main sup, fun i t ht => by
    have hi := St.mem_threads.mpr ⟨_, ht⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    subst i
    rw [St.tree_init_main sup] at ht
    cases Option.some.inj ht
    exact ended_ret x⟩
  have nb : ¬ M.withSched.Blocked (run (St.init c)) w := by
    intro hb
    obtain ⟨_, _, path, stuck⟩ := Machine.poolDeadlocks_of_blocked he hb
    cases path with
    | step h _ => exact Pool.not_poolStep_init sup (Tree.ret_ne_node x) h
    | refl =>
      rcases stuck with ⟨nd, _⟩ | ⟨_, _, _, _, _, bad⟩
      · exact nd ⟨x, done⟩
      · exact h0 _ _ bad
  unfold c at nb
  rw [Machine.outPlus, Pool.out_sched_ret he]
  simp [nb]

theorem prog3_out (V : RA.View A) (m : RAV.Mem A) :
    closed (overT A) ((prog3 (𝔸 := A)).den ()) V m =
      some {some (some (Res.mk ∅ (Val.num 7, (overT A).erase m)))} := by
  let R := overT A
  have cmp := ClosedOverPlus.plug R not_blocked specs_valid (eff_actValid A)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ h => (h.2.2 rfl).elim)
    (SSA.RunOrder.SC.Std.prog3_eq (𝔸 := A) true)
    (K := fun _ _ => True) .hole PUnit.unit (o := Obs.obs ⊤ ∅) ⟨rfl, rfl⟩ (R.curAt_emp V m)
  change closed R ((prog3 (𝔸 := A)).den ()) V m =
    closed R ((exit7 (𝔸 := A) (Γ := [])).den ()) V m ∧ _ at cmp
  have nf := mt (erased_eq_none_iff R).mpr (cmp.1 ▸ cmp.2)
  rw [cmp.1, closed, erase_of_not_faults R nf]
  have hx : (exit7 (𝔸 := A) (Γ := [])).den () = Tree.ret (Val.num 7 : Val A) := by
    simp only [exit7, CTm.den]
    rw [Interpretation.val_lg]
    exact congrArg Tree.ret (val_numT 7 (𝔸 := A) (Γ := []) ())
  rw [hx, Tree.forget_ret]
  exact ret R.sc_equivariant mt_not_blocked (Val.num 7 : Val A) (R.erase m)

-- Hold the SC precondition and erased heap fixed and change only the view.
theorem stale (l : A) :
    let R := overT A
    let h := Heap.single l (Val.num 0)
    closed R (SSA.Std.readRet l) .zero (R.lift h) = none ∧
      closed R (SSA.Std.readRet l) (R.vlift h) (R.lift h) ≠ none := by
  let R := overT A
  let h := Heap.single l (Val.num 0)
  obtain ⟨valid, fault⟩ := ClosedOver.stale_read l
  have current : R.CurAt (R.vlift h) h (R.lift h) :=
    ⟨R.lift h, ⟨emp, join_comm (join_emp _)⟩, R.erase_lift h, R.cur_lift h⟩
  exact ⟨(erased_eq_none_iff R).mpr ⟨_, _, .refl _ _, fault⟩,
    fun bad => ClosedOver.not_faults valid current ((erased_eq_none_iff R).mp bad)⟩

end SSA.Refinement.ClosedOverPlus.Proofs

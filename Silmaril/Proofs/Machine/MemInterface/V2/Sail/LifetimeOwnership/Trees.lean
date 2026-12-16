module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff.Defs
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

/-! Use the erased continuations of Krishnaswami's program as in the
whole-cell passing example. This word includes checked allocation and retirement. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

open _root_.SSA _root_.SSA.Std Ref Nom Handoff
open MixedScheduler (Site)
open Silmaril.X86.MemoryModel.Tso (Execution)
open Silmaril.SSA.MemoryDialects.Typed (continuation)

noncomputable section

private abbrev T := SchedulerRA.Tree (Val Nat)

private def stop : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim

private def child (a : Nat) : T := SSA.Tree.node ⟨.inl (.inl .write), (a, Val.num 1)⟩ (fun _ => stop)

private def cleanup (a : Nat) (v : Val Nat) : T :=
  SSA.Tree.node ⟨.inl (.inl .free), a⟩ (fun _ => SSA.Tree.ret v)

private def read (a : Nat) : T := SSA.Tree.node ⟨.inl (.inl .read), a⟩ (cleanup a)

private def wait (a j : Nat) : T := SSA.Tree.node ⟨.inr .join, j⟩ (fun _ => read a)

private def fork (a : Nat) : T :=
  SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (wait a) (fun _ => child a))

private theorem shape :
    SSA.Tree.forget ((prog1 (𝔸 := Nat)).den PUnit.unit) =
      SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 0⟩ fork := by
  simp only [prog1, child1, InfiniteScheduler.den_op, CTm.den_fork, CTm.den_join, SSA.Tree.bind_node]
  erw [val_numT, SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext a
  unfold fork
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext b
  cases b <;> simp only [wait, child, Sum.elim_inl, Sum.elim_inr] <;> erw [SSA.Tree.forget_node]
  · erw [Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    unfold read
    erw [SSA.Tree.forget_node, Std.val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext v
    unfold cleanup
    erw [SSA.Tree.forget_node, Std.val_var_s, Std.val_var_s, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    simp only [CTm.den, Model.val, Model.var]
    erw [SSA.Tree.forget_ret]
  · erw [val_pair, Std.val_var_z, val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    simp only [CTm.den, SSA.Tree.stopT, stop]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    exact PEmpty.elim w

theorem resume {σ : RAModelBridge.Scheduler Nat (Val Nat)} {i : Thr Nat}
    {k : InfiniteScheduler.Sig.Act} {f : InfiniteScheduler.Sig.R k → SchedulerRA.Tree (Val Nat)}
    (node : σ.tree i = some (SSA.Tree.node k f)) (r : InfiniteScheduler.Sig.R k) :
    (σ.setTree i (f r)).tree i = some (f r) :=
  St.tree_setTree_self (St.mem_threads.mpr ⟨_, node⟩) (continuation node r)

variable {q : Site (Val Nat)} {c : Cell}

/-- Permit other live threads at the cut. They need not step during the handoff. -/
theorem handoff_control (here : q.pool.tree Thr.main = some (SSA.Tree.forget ((prog1 (𝔸 := Nat)).den PUnit.unit)))
    (fresh : c.addr ∉ q.known) (outside : c.addr ∉ supp (𝔸 := Nat) q.pool) (avoid : Finset Nat) :
    ∃ j z, j ≠ 0 ∧ j ∉ avoid ∧ Execution (Issue 0) q (word c j) z ∧
      z.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) ∧ z.pool.thr.dom = q.pool.thr.dom := by
  rw [shape] at here
  let a := c.addr
  let u : Site (Val Nat) := ⟨q.pool.setTree Thr.main (fork a), q.known ∪ {a}⟩
  have born : Issue 0 q (.alloc 0 c 0) u := .alloc (i := Thr.main) (b := 0) here fresh outside
  have node : u.pool.tree Thr.main = some (fork a) := resume here a
  obtain ⟨j, hj⟩ := Finset.exists_notMem (insert 0 (avoid ∪ (q.pool.thr.dom ∪ (u.known ∪ supp u.pool))))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hj
  obtain ⟨nz, avoid', unused, known, fresh'⟩ := hj
  have ne : Thr.main ≠ .inl j := fun h => nomatch h
  let v : Site (Val Nat) := ⟨(u.pool.setTree Thr.main (wait a j)).addThr j (child a), u.known ∪ {j}⟩
  have spawn : Issue 0 u (.sync 0 (.spawn j)) v := .sync (.fork (i := Thr.main) node fresh' known)
  have parent : v.pool.tree Thr.main = some (wait a j) :=
    (St.tree_addThr_of_ne ne _).trans (resume node (.inl j))
  have worker : v.pool.tree (.inl j) = some (child a) :=
    St.tree_addThr_self _ j (continuation node (.inr .unit))
  let w : Site (Val Nat) := ⟨v.pool.setTree (.inl j) stop, v.known⟩
  have put : Issue 0 v (.write j c 1) w := .write (.mem (.write (b := 1) worker))
  have stopped : w.pool.tree (.inl j) = some stop := resume worker .unit
  have pending : w.pool.tree Thr.main = some (wait a j) := (St.tree_setTree_of_ne ne _).trans parent
  have mode : w.pool.mode j = some .joinable := (St.mode_setTree ..).trans (St.mode_addThr_self ..)
  have ready : w.pool.JoinReady j := St.joinReady_iff.mpr ⟨mode, _, stopped, .inr ⟨_, rfl⟩⟩
  have ack : Issue 0 w (.sync j .finish) w := .sync (.finish stopped (.inr ⟨_, rfl⟩))
  let x : Site (Val Nat) := ⟨(w.pool.setTree Thr.main (read a)).dropThr j, w.known⟩
  have join : Issue 0 w (.sync 0 (.join j)) x := .sync (.join pending ready)
  have main : x.pool.tree Thr.main = some (read a) := (St.tree_dropThr_of_ne ne).trans (resume pending .unit)
  let y : Site (Val Nat) := ⟨x.pool.setTree Thr.main (cleanup a (.num 1)), x.known⟩
  have get : Issue 0 x (.read 0 c 1) y := .read (.mem (.read (b := 1) main))
  have found : y.pool.tree Thr.main = some (cleanup a (.num 1)) := resume main (.num 1)
  let z : Site (Val Nat) := ⟨y.pool.setTree Thr.main (SSA.Tree.ret (.num 1)), y.known⟩
  have free : Issue 0 y (.free 0 c) z := .free found
  have ret : z.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) := resume found .unit
  have exit : Issue 0 z (.sync 0 .finish) z := .sync (.finish ret (.inl ⟨_, rfl⟩))
  refine ⟨j, z, nz, avoid', .cons born (.cons spawn (.cons put (.cons ack
    (.cons join (.cons get (.cons free (.cons exit (.nil _)))))))), ret, ?_⟩
  simp [z, y, x, w, v, u, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_addThr, unused]

end

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Proofs

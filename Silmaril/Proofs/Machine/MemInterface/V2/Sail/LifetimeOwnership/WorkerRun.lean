module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff
import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs

open _root_.SSA Nom Ref Std
open MixedScheduler (Site Ready)
open Silmaril.X86.MemoryModel.Tso RaceUB
open LifetimeOwnership.Proofs (combine resume installed changeTable unchanged empty_mask one)
open Silmaril.SSA.MemoryDialects.Typed (continuation)
noncomputable section

private abbrev T := SchedulerRA.Tree (Val Nat)

private def body : T := SSA.Tree.forget ((prog1 (𝔸 := Nat)).den PUnit.unit)
private def wait (i : Nat) : T := SSA.Tree.node ⟨.inr .join, i⟩ (fun _ => body)
private def stop : T := SSA.Tree.node ⟨.inr .stop, .unit⟩ PEmpty.elim
private def retire (a : Nat) : T := SSA.Tree.node ⟨.inl (.inl .free), a⟩ (fun _ => stop)
private def privateByte : T := SSA.Tree.node ⟨.inl (.inl .alloc), Val.num 2⟩ retire

private theorem shape : SSA.Tree.forget (program.den PUnit.unit) =
    (SSA.Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim wait (fun _ => privateByte)) : T) := by
  simp only [program, child, CTm.den_fork, CTm.den_join, InfiniteScheduler.den_op, SSA.Tree.bind_node]
  erw [SSA.Tree.forget_node]
  refine congrArg (SSA.Tree.node _) ?_
  funext r
  cases r <;> simp only [wait, privateByte, Sum.elim_inl, Sum.elim_inr] <;> erw [SSA.Tree.forget_node]
  · erw [Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    erw [CTm.den_wk]
    rfl
  · erw [val_numT]
    refine congrArg (SSA.Tree.node _) ?_
    funext a
    unfold retire
    erw [SSA.Tree.forget_node, Std.val_var_z]
    refine congrArg (SSA.Tree.node _) ?_
    funext u
    simp only [CTm.den, SSA.Tree.stopT, stop]
    erw [SSA.Tree.ret_bind, SSA.Tree.thrOp_bind, SSA.Tree.forget_node]
    refine congrArg (SSA.Tree.node _) ?_
    funext w
    exact PEmpty.elim w

variable {g : Heap Nat} {h : Alloc.Heap} {a b i : Nat} {c : Cell}

private theorem control (hc : Handoff.Compatible g h c.addr) (avoid : Nat) :
    ∃ i z, i ≠ 0 ∧ i ≠ avoid ∧ Execution (Issue 0) (entry g h).site (first c i) z ∧
      z.pool.tree Thr.main = some body ∧ z.pool.thr.dom = ∅ ∧
      z.known = ((entry g h).site.known ∪ {i}) ∪ {c.addr} := by
  let q := (entry g h).site
  have hs := SSA.Tree.forget_supports (CTm.supports_den program PUnit.unit)
  have node : q.pool.tree Thr.main = some (SSA.Tree.forget (program.den PUnit.unit)) :=
    St.tree_init_main ⟨_, hs⟩
  rw [shape] at node
  obtain ⟨i, hi⟩ := Finset.exists_notMem (insert 0 (insert avoid (insert c.addr (q.known ∪ supp q.pool))))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hi
  obtain ⟨nz, ha, ne, known, outside⟩ := hi
  have other : Thr.main ≠ .inl i := fun e => nomatch e
  let u : Site (Val Nat) := ⟨(q.pool.setTree Thr.main (wait i)).addThr i privateByte, q.known ∪ {i}⟩
  have fork : MixedScheduler.Issue 0 q (.sync 0 (.spawn i)) u :=
    .fork (i := Thr.main) node outside known
  have parent : u.pool.tree Thr.main = some (wait i) :=
    (St.tree_addThr_of_ne other _).trans (resume node (.inl i))
  have worker : u.pool.tree (.inl i) = some privateByte :=
    St.tree_addThr_self _ i (continuation node (.inr .unit))
  have fresh : c.addr ∉ u.known := by
    change c.addr ∉ insert 0 (supp g) ∪ {i}
    have pos : 0 < c.addr := hc.room.1.1
    simp [hc.fresh, pos.ne', Ne.symm ne]
  have absent : c.addr ∉ supp (𝔸 := Nat) u.pool := by
    obtain ⟨_, inv⟩ := RangeOwnership.of_certified (certified g) hc.bytes
    obtain ⟨_, _, _, _, _, _, _, inv', _⟩ := RangeOwnership.block_permissions inv
      (.cons fork (.nil _)) (.cons rfl (.nil h.bytes))
    exact fun he => fresh (inv'.known (supp_subset inv'.rel.corr.supports he))
  let v : Site (Val Nat) := ⟨u.pool.setTree (.inl i) (retire c.addr), u.known ∪ {c.addr}⟩
  have born : Issue 0 u (.alloc i c 2) v := .alloc (i := .inl i) (b := 2) worker fresh absent
  have made : v.pool.tree (.inl i) = some (retire c.addr) := resume worker c.addr
  let w : Site (Val Nat) := ⟨v.pool.setTree (.inl i) stop, v.known⟩
  have free : Issue 0 v (.free i c) w := .free made
  have done : w.pool.tree (.inl i) = some stop := resume made .unit
  have pending : w.pool.tree Thr.main = some (wait i) :=
    (St.tree_setTree_of_ne other _).trans ((St.tree_setTree_of_ne other _).trans parent)
  have mode : w.pool.mode i = some .joinable :=
    (St.mode_setTree ..).trans ((St.mode_setTree ..).trans (St.mode_addThr_self ..))
  have ack : Issue 0 w (.sync i .finish) w := .sync (.finish done (.inr ⟨_, rfl⟩))
  let z : Site (Val Nat) := ⟨(w.pool.setTree Thr.main body).dropThr i, w.known⟩
  have join : Issue 0 w (.sync 0 (.join i)) z :=
    .sync (.join pending (St.joinReady_iff.mpr ⟨mode, _, done, .inr ⟨_, rfl⟩⟩))
  have here : z.pool.tree Thr.main = some body := (St.tree_dropThr_of_ne other).trans (resume pending .unit)
  refine ⟨i, z, nz, ha, .cons (.sync fork) (.cons born (.cons free (.cons ack (.cons join (.nil _))))),
    here, ?_, rfl⟩
  have empty : q.pool.thr.dom = ∅ := rfl
  simp [z, w, v, u, St.thr_dom_setTree, St.thr_dom_dropThr, St.thr_dom_addThr, empty]

end
end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Proofs

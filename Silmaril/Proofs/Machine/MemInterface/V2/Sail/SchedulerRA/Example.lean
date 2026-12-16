module

public import Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SchedulerRA.Scheduler

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs

open Silmaril.X86.MemoryModel.Tso
open SSA.RAModelBridge (Scheduler)

open SSA.Ref (CTm)
open SSA.RAModelBridge (Sig)

private theorem erase_reply {S : SSA.ActSig} {F : Type} (k : S.Kind) (v : S.Arg k) :
    SSA.Tree.forget ((SSA.Tree.thrF (𝔸 := Nat) (Fml := F)
      (SSA.Tree.op (⟨k, v⟩ : S.Act))).bind (fun b => SSA.Tree.ret b)) =
      SSA.Tree.node (⟨.inl k, v⟩ : (SSA.thrSig Nat S).Act) (fun x => SSA.Tree.ret x) := by
  rw [SSA.Tree.op, SSA.Tree.thrF_node_mk, SSA.Tree.bind_node]
  refine (SSA.Tree.forget_node (.inl k) v _).trans ?_
  congr 1
  funext b
  change S.R ⟨k, v⟩ at b
  rw [SSA.Tree.thrF_ret, SSA.Tree.ret_bind, SSA.Tree.forget_ret]
  rfl

private theorem erased_read (a : Nat) :
    SSA.Tree.forget (readRegion.den (PUnit.unit, a)) =
      (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.read), a⟩
        (fun x => SSA.Tree.ret x) : Tree (SSA.Val Nat)) := by
  simp only [readRegion, CTm.den, SSA.Ref.Model.val, SSA.Ref.Model.var]
  exact erase_reply (S := Sig Nat) (F := SSA.Std.Fml Nat) (.inl SSA.Std.SEOp.read) a

theorem read_exits (root : Nat) (a : BitVec 64) (b : Byte) :
    let u := single a.toNat b
    let c := SSA.RAModelBridge.start root (readRegion.den (PUnit.unit, a.toNat)) (SSA.Heap.single a.toNat (value b))
    ∃ d, RA.Runs (program root) c.pool d.pool u [.load root a.toNat [b]] u ∧
      SSA.RAModelBridge.Exits root c ∅ (value b) d ∧ agrees u d.mem.heap := by
  let u := single a.toNat b
  let w := SSA.Heap.single a.toNat (value b)
  let c := SSA.RAModelBridge.start root (readRegion.den (PUnit.unit, a.toNat)) w
  have node : c.pool.tree SSA.Thr.main =
      some (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.read), a.toNat⟩ (fun x => SSA.Tree.ret x) : Tree (SSA.Val Nat)) := by
    have h := readRegion.supports_den (PUnit.unit, a.toNat)
    unfold c SSA.RAModelBridge.start SSA.RAModelBridge.startAt
    rw [SSA.St.tree_init_main ⟨_, SSA.Tree.forget_supports h⟩, erased_read]
  let τ := c.pool.setTree SSA.Thr.main (SSA.Tree.ret (value b))
  have issue : Issue root c.pool (.load root a.toNat [b]) τ := .read (i := .main) node
  have sc : RaceLadder.Runs .sc (program root) c.pool τ u [.load root a.toNat [b]] u := by
    apply (Visible.sc_iff ..).mpr
    refine ⟨realize (.cons issue (.nil _)) (by simp [addressable]), ?_⟩
    exact .cons (.load _ _ _ _ (by simp [readMem, u, single])) (.nil _)
  have eq : agrees u w := by
    intro x
    by_cases hx : x = a.toNat <;> simp [u, single, w, SSA.Heap.single_val, hx]
  obtain ⟨d, _, run, pool, heap, _⟩ := runs (c := c) (w := w) sc rfl eq (.inl (by
    simp only [List.forall_mem_singleton, mapped]; exact Finset.mem_singleton_self _))
  have done : τ.Done (value b) := by
    constructor
    · have h := SSA.St.tree_setTree_self (SSA.St.main_mem_threads c.pool)
        (t := SSA.Tree.ret (value b)) ⟨∅, by intro π _; rw [SSA.Tree.smul_ret, value, SSA.Val.smul_num]⟩
      exact Option.some.inj h
    · intro x e he; cases he
  exact ⟨d, by rw [pool]; exact RaceLadder.base_to_ra sc, ⟨run, pool.symm ▸ done⟩, heap⟩

end Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs

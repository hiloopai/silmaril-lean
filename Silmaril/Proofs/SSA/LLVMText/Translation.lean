module

public import Silmaril.SSA.LLVMText.Defs
import Silmaril.SSA.SQLite.LLVMLifting.Thms

/-! Correctness of lowering to Neel Krishnaswami's typed SSA. -/

public section

namespace Silmaril.SSA.LLVMText.Proofs

open SimpleProfiles

theorem tree (g : Getter) (p : BitVec 64) :
    g.translate.tree (p, ()) = if p = 0#64 then .done 0#32 else readField .i32 p g.gep.offset := by
  by_cases h : p = 0#64 <;>
    simp [Body.tree, Getter.translate, denote, inputs, lookup, Tree.bind, PureOp.eval, h] <;> rfl

open SQLite.LLVMLifting (load? gep? Inbounds Fits)

theorem eval_eq (g : Getter) (obj : Span) (grants : Grants) (heap : Heap) (p : BitVec 64) :
    g.eval obj grants heap p =
      if p = 0#64 then some (0#32, heap)
      else (load? obj grants heap .i32 p g.gep.offset g.align).map (fun v => (v, heap)) := by
  have ptrs : g.pointers p = (p, p) := by cases hs : g.spill <;> simp [Getter.pointers, hs]
  have edge : g.takesRead p = decide (p ≠ 0#64) := by
    cases ht : g.testEq <;> by_cases hp : p = 0#64 <;> simp [Getter.takesRead, ht, hp]
  rw [Getter.eval, ptrs]
  simp only [edge, decide_eq_true_eq]
  by_cases hp : p = 0#64 <;> simp [hp] <;> rfl

theorem correct (g : Getter) : g.Translates g.translate := by
  intro obj p safe grants heap
  rw [tree, eval_eq]
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp, ite_eq_left hp]
    rfl
  · rw [ite_eq_right hp, ite_eq_right hp, SQLite.LLVMLifting.load_eq grants heap .i32 (safe hp)]
    by_cases ok : Allowed grants.reads .i32 p g.gep.offset <;>
      simp [readField, Tree.runMem, ok] <;> rfl

theorem run_eq (g : Getter) (obj : Span) (grants : Grants) (heap : Heap) (p : BitVec 64) :
    g.run obj grants heap p = g.eval obj grants heap p := by
  unfold Getter.run
  split
  · exact correct g obj p ‹_› grants heap
  · rename_i bad
    have nz : p ≠ 0#64 := fun z => bad (fun h => (h z).elim)
    rw [eval_eq, ite_eq_right nz]
    by_cases ok : Inbounds obj p g.gep.offset
    · have misfit : ¬ Fits obj .i32 (p.toNat + g.gep.offset) g.align :=
        fun fits => bad (fun _ => ⟨ok, fits⟩)
      simp [load?, gep?, ok, SQLite.LLVMLifting.gep_address ok, misfit]
      rfl
    · simp [load?, gep?, ok]
      rfl

end Silmaril.SSA.LLVMText.Proofs

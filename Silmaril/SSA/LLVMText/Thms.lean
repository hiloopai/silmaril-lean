module

public import Silmaril.SSA.LLVMText.Defs
import Silmaril.Proofs.SSA.LLVMText.Translation

/-! # Static checks and semantic translation to Neel Krishnaswami's typed SSA -/

public section

namespace Silmaril.SSA.LLVMText

open SimpleProfiles

/-- Check spelling and static semantics without assuming anything about a heap. -/
theorem Checked.valid {s : String} (c : Checked s) :
    lex s = c.ir.tokens ∧ c.ir.WellFormed :=
  ⟨c.spelling, c.wellFormed⟩

/-- Null short-circuits the guarded field access. -/
theorem Getter.eval_eq (g : Getter) (obj : Span) (grants : Grants) (heap : Heap) (p : BitVec 64) :
    g.eval obj grants heap p =
      if p = 0#64 then some (0#32, heap)
      else (SQLite.LLVMLifting.load? obj grants heap .i32 p g.gep.offset g.align).map (fun v => (v, heap)) :=
  Proofs.eval_eq g obj grants heap p

/-- Exact requests before interpreting them. No read on null and no external store. -/
theorem Getter.translate_tree (g : Getter) (p : BitVec 64) :
    g.translate.tree (p, ()) = if p = 0#64 then .done 0#32 else readField .i32 p g.gep.offset :=
  Proofs.tree g p

/-- Uniform in byte contents and grants. See `Getter.Safe` for the guard. -/
theorem Getter.translate_correct (g : Getter) : g.Translates g.translate :=
  Proofs.correct g

/-- The guarded SSA client agrees even on rejected invocations. -/
theorem Getter.run_eq (g : Getter) (obj : Span) (grants : Grants) (heap : Heap) (p : BitVec 64) :
    g.run obj grants heap p = g.eval obj grants heap p :=
  Proofs.run_eq g obj grants heap p

end Silmaril.SSA.LLVMText

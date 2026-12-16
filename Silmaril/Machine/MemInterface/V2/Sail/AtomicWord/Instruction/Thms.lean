module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Instruction.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.Instruction.Agreement

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

open Silmaril.X86.Concurrency
open Futex (Addr Word)

/-- Value agreement including failed comparisons. No machine-code translation is assumed. -/
theorem cir_result (c : Cmd) (old : Word) (rs : Cir.Regs) :
    c.op.cir.result rs 4 old.toNat (BitVec.ofNat 64 c.desired.toNat) = (c.next old).toNat :=
  Proofs.cir_result c old rs

namespace Instruction

open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width w32 w64)

theorem typed (i : Opcode) : Tm.HasType [Ty.base w64] (term i) (Ty.base w32) :=
  .op (.var rfl)

/-- Exact correspondence at an aligned address for any of the three handlers. -/
theorem eval_iff {T S : Type} (H : Control.Handler api T (Event T) S) (t : T)
    (i : Opcode) (env : Env Atom) (a : Addr) (atZero : env 0 = ptr a) (s s' : S) (v : Val) :
    Tm.Eval (instr H t) env (term i) s v s' ↔
      ∃ old, v = word old ∧
        H t ⟨a, i.op, i.desired⟩ old ⟨t, ⟨a, i.op, i.desired⟩, old⟩ s s' :=
  Proofs.eval_iff H t i env a atZero s s' v

/-- The SC fast path returns zero and acquires the word. -/
theorem fast_free {T : Type} (t : T) (m : Silmaril.X86.MemoryModel.Tso.Mem) (a : Addr)
    (free : Futex.readWord m a = some 0) :
    Tm.Eval (instr sc t) (fun _ => ptr a) (term ⟨.cas 0, 1⟩) m (word 0) (put m a 1) :=
  (eval_iff sc t _ _ a rfl ..).mpr ⟨0, rfl, sc_iff.mpr ⟨rfl, free, rfl⟩⟩

end Instruction
end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

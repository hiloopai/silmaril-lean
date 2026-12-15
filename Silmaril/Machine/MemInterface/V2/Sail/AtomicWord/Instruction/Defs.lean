module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs
public import Silmaril.SSA.Sail.Defs
public import Silmaril.X86.Concurrency.Cir.Defs

/-!
# One atomic instruction in LambdaSSA

The address is a dynamic 64-bit operand. The operation and new value are
immediate operands. The result is the observed 32-bit word.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

open Silmaril.X86.Concurrency
open Futex (Addr Word)

/-- The CIR locked operation with the same value computation. -/
def Op.cir : Op → Cir.RmwOp
  | .cas x => .cas (.lit x.toNat)
  | .exchangeAcquire | .exchangeRelease => .xchg

namespace Instruction

open Silmaril.Isotope.LambdaSSA
open Silmaril.Sail.BitVec (Atom Width w32 w64)

abbrev Val := Silmaril.Isotope.Value Atom

structure Opcode where
  op : Op
  desired : Word

instance : HasTy Opcode (Ty Width) where
  src _ := .base w64
  trg _ := .base w32

def ptr (a : Addr) : Val := .atom ⟨w64, BitVec.ofNat 64 a.val⟩
def word (w : Word) : Val := .atom ⟨w32, w⟩

/-- Reject malformed or unaligned operands. Each evaluation invokes the
supplied Sail handler exactly once. -/
def instr {T S : Type} (H : Control.Handler api T (Event T) S) (t : T)
    (i : Opcode) (arg : Val) (s : S) (r : Val) (s' : S) : Prop :=
  ∃ a old, arg = ptr a ∧ r = word old ∧
    let c := Cmd.mk a i.op i.desired
    H t c old ⟨t, c, old⟩ s s'

/-- Operate on the address in variable zero. -/
def term (i : Opcode) : Tm Opcode := .op i (.var 0)

end Instruction
end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

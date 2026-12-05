module

public import Silmaril.X86.PureLeaf.Defs

/-! # Standard-frame SysV AMD64 leaf certificates

Unoptimized GCC and Clang builds wrap a leaf body in the frame-pointer prologue
`push rbp; mov rbp, rsp` and the epilogue `pop rbp; ret`. This topic accepts
exactly that shape around a body of `PureLeaf.RegisterOp` forms, under the
same CMP rule as `PureLeaf.RegisterRelates`.

The prologue stores the caller's RBP in the eight bytes below the entry stack
pointer and the epilogue loads it back, so these functions are not
register-only in the sense of `Silmaril.X86.PureLeaf`. `Contract/Defs.lean`
states the exact data accesses and the final ABI state. Bodies that spill
arguments or locals to the frame are not accepted.
-/

@[expose] public section

namespace Silmaril.X86.FramedLeaf

open Silmaril.X86.PureLeaf (FunctionObject RegisterOp)

/-- `push rbp; mov rbp, rsp`. -/
def prologue : List Ext.Instr := [.push .rbp, .mov .q (.reg .rbp) .rsp]

/-- `pop rbp; ret`. -/
def epilogue : List Ext.Instr := [.pop .rbp, .ret]

/-- A body of register operations followed by the epilogue. A live CMP
establishes the conditions that selection reads, as in
`PureLeaf.RegisterRelates`. -/
inductive BodyRelates : Bool → List Ext.Instr → List RegisterOp → Prop where
  | done {ready} : BodyRelates ready epilogue []
  | next {ready i op code ops}
      (head : i ∈ op.instructions) (allowed : op.allowed ready = true)
      (tail : BodyRelates (op.cmpAfter ready) code ops) :
      BodyRelates ready (i :: code) (op :: ops)

/-- The decoded function is the prologue followed by a related body. -/
def Relates (code : List Ext.Instr) (ops : List RegisterOp) : Prop :=
  ∃ body, code = prologue ++ body ∧ BodyRelates false body ops

def checkBody (ready : Bool) (code : List Ext.Instr) : List RegisterOp → Bool
  | [] => decide (code = epilogue)
  | op :: ops =>
    match code with
    | i :: tail =>
      decide (i ∈ op.instructions) && op.allowed ready &&
        checkBody (op.cmpAfter ready) tail ops
    | [] => false

/-- Reject unsupported metadata and validate the offered body operations
against the canonical decoding of the exact function suffix. -/
def check (f : FunctionObject) (ops : List RegisterOp) : Bool :=
  match f.decode with
  | some code => decide (code.take 2 = prologue) && checkBody false (code.drop 2) ops
  | none => false

end Silmaril.X86.FramedLeaf

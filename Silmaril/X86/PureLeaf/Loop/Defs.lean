module

public import Silmaril.X86.PureLeaf.Listing.Defs

/-! A syntactic gate for register-only leaves with one short conditional back edge. -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.Loop

open Listing (Entry)

/-- Register writes allowed by this gate. All other instructions are rejected
below. A memory-form operand cannot enter through a register-form match. -/
def writes : Ext9.Instr → Option (List Reg)
  | .ext8 (.base (.movI32 r _)) => some [r]
  | .ext8 (.base (.mov _ (.reg r) _)) => some [r]
  | .ext8 (.base (.aluI8 _ .add (.reg r) _)) => some [r]
  | .ext8 (.base (.incdec _ _ (.reg r))) => some [r]
  | .ext8 (.base (.shift _ _ (.reg r) (.imm _))) => some [r]
  | .ext8 (.base (.aluI _ .cmp (.reg _) _)) => some []
  | .ext8 (.base (.aluI8 _ .cmp (.reg _) _)) => some []
  | .ext8 (.base (.alu _ .cmp (.reg _) _)) => some []
  | .ext8 (.base (.jcc8 _ _)) => some []
  | .ext8 (.base (.nop _)) => some []
  | .ext8 (.base .ret) => some []
  | _ => none

/-- Offsets are relative to the symbol, before the load bias. Use signed
arithmetic until the target is checked against an instruction boundary. -/
def branchTarget (e : Entry) : Option Int :=
  match e.instruction with
  | .ext8 (.base (.jcc8 _ rel)) => some (Int.ofNat (e.offset + e.length) + rel.toInt)
  | _ => none

def isRet (e : Entry) : Bool :=
  match e.instruction with
  | .ext8 (.base .ret) => true
  | _ => false

def edges (e : Entry) : List Int :=
  if isRet e then [] else
    Int.ofNat (e.offset + e.length) :: (branchTarget e).toList

/-- Check the exact bytes, all branch targets and fallthroughs, at least one
RET, a single strictly backward branch to `head`, and the scratch frame.
Step proofs still discharge the condition flags and progress invariant. -/
def check (f : FunctionObject) (code : List Entry) (head : Nat) (scratch : List Reg) : Bool :=
  Listing.check f code &&
    decide (Reg.rsp ∉ scratch) &&
    code.any isRet &&
    ((code.filter fun e => (branchTarget e).any (· ≤ Int.ofNat e.offset)).map branchTarget
      == [some (Int.ofNat head)]) &&
    code.all fun e =>
      (branchTarget e != some (Int.ofNat e.offset)) &&
      (edges e).all (fun target => code.any (fun dest => target == Int.ofNat dest.offset)) &&
      (writes e.instruction).any (fun regs => regs.all (fun r => decide (r ∈ scratch)))

/-- A nonreturning, data-access-free prefix, expressed as extension of any
first-return trace from its endpoint. -/
def Prefix (exit : Word) (slot n : Nat) (before after : MState) : Prop :=
  ∀ {k final}, CFG.FirstReturn exit slot k after final → CFG.FirstReturn exit slot (k + n) before final

end Silmaril.X86.PureLeaf.Loop

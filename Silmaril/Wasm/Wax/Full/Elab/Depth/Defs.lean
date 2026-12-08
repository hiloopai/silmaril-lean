module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Nesting depth of an instruction

`nestDepth i` is the nesting depth of `i`: one for the instruction itself, plus the largest
depth among its direct sub-instructions (operands, and the statements of its bodies, arms and
handlers, the positions `InstrDesc.mapInfo` maps). A leaf has depth `1`.

It is defined by structural recursion over the nested inductive, mirroring
`InstrDesc.mapInfo`, so it is computable and reduces in the kernel. The dispatcher derives its
budget from it (`Elab.elabBudget`). -/

namespace Silmaril.Wasm.Wax.Full.Elab

open Silmaril.Wasm.Wax.Full

mutual

/-- The largest nesting depth among the sub-instructions of a description (`0` if none). -/
def descDepth {ι : Type} : InstrDesc ι → Nat
  | .block _ _ x2 => blockDepth x2
  | .loop _ _ x2 => blockDepth x2
  | .while_ _ x1 x2 x3 => max (nestDepth x1) (max (optDepth x2) (blockDepth x3))
  | .if_ _ _ x2 x3 x4 => max (nestDepth x2) (max (blockDepth x3) (blockOptDepth x4))
  | .tryTable _ _ _ x3 => blockDepth x3
  | .try_ _ _ x2 x3 x4 => max (blockDepth x2) (max (labelledDepth x3) (blockOptDepth x4))
  | .tryCatch _ _ x2 x3 => max (blockDepth x2) (armsDepth x3)
  | .unreachable => 0
  | .nop => 0
  | .hole => 0
  | .null => 0
  | .get _ => 0
  | .path _ _ => 0
  | .set _ _ x2 => nestDepth x2
  | .tee _ x1 => nestDepth x1
  | .call x0 x1 => max (nestDepth x0) (listDepth x1)
  | .tailCall x0 x1 => max (nestDepth x0) (listDepth x1)
  | .labelled _ x1 => nestDepth x1
  | .char _ => 0
  | .string _ _ => 0
  | .int _ => 0
  | .float _ => 0
  | .cast x0 _ => nestDepth x0
  | .castDesc x0 _ x2 => max (nestDepth x0) (nestDepth x2)
  | .test x0 _ => nestDepth x0
  | .nonNull x0 => nestDepth x0
  | .struct _ x1 => fieldsDepth x1
  | .structDefault _ => 0
  | .structDesc x0 x1 => max (nestDepth x0) (fieldsDepth x1)
  | .structDefaultDesc x0 => nestDepth x0
  | .structGet x0 _ => nestDepth x0
  | .getDescriptor x0 => nestDepth x0
  | .structSet x0 _ x2 => max (nestDepth x0) (nestDepth x2)
  | .array _ x1 x2 => max (nestDepth x1) (nestDepth x2)
  | .arrayDefault _ x1 => nestDepth x1
  | .arrayFixed _ x1 => listDepth x1
  | .arraySegment _ _ x2 x3 => max (nestDepth x2) (nestDepth x3)
  | .arrayGet x0 x1 => max (nestDepth x0) (nestDepth x1)
  | .arraySet x0 x1 x2 => max (nestDepth x0) (max (nestDepth x1) (nestDepth x2))
  | .binOp _ x1 x2 => max (nestDepth x1) (nestDepth x2)
  | .unOp _ x1 => nestDepth x1
  | .let_ _ x1 => optDepth x1
  | .br _ x1 => optDepth x1
  | .brIf _ x1 => nestDepth x1
  | .brTable _ x1 => nestDepth x1
  | .dispatch x0 _ _ x3 => max (nestDepth x0) (labelledDepth x3)
  | .match_ x0 x1 x2 => max (nestDepth x0) (max (matchArmsDepth x1) (blockDepth x2))
  | .brOnNull _ x1 => nestDepth x1
  | .brOnNonNull _ x1 => nestDepth x1
  | .brOnCast _ _ x2 => nestDepth x2
  | .brOnCastFail _ _ x2 => nestDepth x2
  | .brOnCastDescEq _ _ x2 x3 => max (nestDepth x2) (nestDepth x3)
  | .brOnCastDescEqFail _ _ x2 x3 => max (nestDepth x2) (nestDepth x3)
  | .throw _ x1 => listDepth x1
  | .throwRef x0 => nestDepth x0
  | .contNew _ x1 => nestDepth x1
  | .contBind _ _ x2 => listDepth x2
  | .suspend _ x1 => listDepth x1
  | .resume _ _ x2 => listDepth x2
  | .resumeThrow _ _ _ x3 => listDepth x3
  | .resumeThrowRef _ _ x2 => listDepth x2
  | .switch _ _ x2 => listDepth x2
  | .on x0 _ => nestDepth x0
  | .return_ x0 => optDepth x0
  | .sequence x0 => listDepth x0
  | .select x0 x1 x2 => max (nestDepth x0) (max (nestDepth x1) (nestDepth x2))
  | .ifAnnotation _ x1 x2 => max (blockDepth x1) (blockOptDepth x2)

/-- The nesting depth of an instruction: `1 + descDepth` of its description. -/
def nestDepth {ι : Type} : Instr ι → Nat
  | .mk d _ _ => descDepth d + 1

/-- `nestDepth` of an optional instruction (`0` if none). -/
def optDepth {ι : Type} : Option (Instr ι) → Nat
  | none => 0
  | some i => nestDepth i

/-- The largest `nestDepth` in a list (`0` if empty). -/
def listDepth {ι : Type} : List (Instr ι) → Nat
  | [] => 0
  | i :: is => max (nestDepth i) (listDepth is)

/-- `listDepth` of a located block. -/
def blockDepth {ι : Type} : Located (List (Instr ι)) → Nat
  | ⟨is, _⟩ => listDepth is

/-- `blockDepth` of an optional block (`0` if none). -/
def blockOptDepth {ι : Type} : Option (Located (List (Instr ι))) → Nat
  | none => 0
  | some b => blockDepth b

/-- The largest `blockDepth` among labelled blocks (`try_legacy` catches, `dispatch` arms). -/
def labelledDepth {ι : Type} : List (Ident × Located (List (Instr ι))) → Nat
  | [] => 0
  | (_, b) :: rest => max (blockDepth b) (labelledDepth rest)

/-- The largest `blockDepth` among `match` arms. -/
def matchArmsDepth {ι : Type} : List (MatchPattern × Located (List (Instr ι))) → Nat
  | [] => 0
  | (_, b) :: rest => max (blockDepth b) (matchArmsDepth rest)

/-- The largest `optDepth` among struct-literal fields. -/
def fieldsDepth {ι : Type} : List (Ident × Option (Instr ι)) → Nat
  | [] => 0
  | (_, e) :: rest => max (optDepth e) (fieldsDepth rest)

/-- The largest `blockDepth` among structured-`try` arms. -/
def armsDepth {ι : Type} : List (TryCatchArm ι) → Nat
  | [] => 0
  | .mk _ _ _ b :: rest => max (blockDepth b) (armsDepth rest)

end

end Silmaril.Wasm.Wax.Full.Elab

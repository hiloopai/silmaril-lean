module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # The lowering depth of an instruction

`lowerDepth i` is a structural measure of `i`: one more than the largest `lowerDepth` of the
instructions directly inside it. It is the budget that the lowering dispatcher (`Lower.lowerAt`)
falls back to when its own fuel runs out, so it has to bound the nesting of every recursive
call that the registered lanes make. Two production recursions do not go to a sub-instruction,
and the measure counts both:

* a `tailCall f args` that another lane owns is lowered through the dispatcher as the plain
  `call f args` (`Lower.Calls.lower?`). The tail call therefore counts one level more than
  that call.
* a struct-literal shorthand field `{x}` is lowered as the instruction `x`, a `get` of depth
  `1` (`Lower.GC.fieldArgs`). It therefore counts as a sub-instruction of depth `1`.

`Lower.Total.Thms` proves that this bound suffices for every production lane. -/

namespace Silmaril.Wasm.Wax.Full.Lower

mutual

/-- The lowering depth of an instruction: one more than its description's. -/
def lowerDepth {ι : Type} : Instr ι → Nat
  | .mk d _ _ => descDepth d + 1

/-- The largest lowering depth of the instructions directly inside a description, with the
`tailCall` adjustment described in the module docstring. -/
def descDepth {ι : Type} : InstrDesc ι → Nat
  | .block _ _ b => blockDepth b
  | .loop _ _ b => blockDepth b
  | .while_ _ c s b => max (lowerDepth c) (max (optDepth s) (blockDepth b))
  | .if_ _ _ c t e => max (lowerDepth c) (max (blockDepth t) (blockOptDepth e))
  | .tryTable _ _ _ b => blockDepth b
  | .try_ _ _ b cs ca => max (blockDepth b) (max (labelledDepth cs) (blockOptDepth ca))
  | .tryCatch _ _ b arms => max (blockDepth b) (armsDepth arms)
  | .unreachable | .nop | .hole | .null | .get _ | .path _ _ => 0
  | .char _ | .string _ _ | .int _ | .float _ | .structDefault _ => 0
  | .set _ _ v | .tee _ v | .labelled _ v | .cast v _ | .test v _ | .nonNull v => lowerDepth v
  | .structDefaultDesc v | .structGet v _ | .getDescriptor v | .arrayDefault _ v => lowerDepth v
  | .unOp _ v | .brIf _ v | .brTable _ v | .brOnNull _ v | .brOnNonNull _ v => lowerDepth v
  | .brOnCast _ _ v | .brOnCastFail _ _ v | .throwRef v | .contNew _ v | .on v _ => lowerDepth v
  | .call f args => max (lowerDepth f) (listDepth args)
  | .tailCall f args => max (lowerDepth f) (listDepth args) + 1
  | .castDesc a _ b | .structSet a _ b | .array _ a b | .arraySegment _ _ a b => max (lowerDepth a) (lowerDepth b)
  | .arrayGet a b | .binOp _ a b | .brOnCastDescEq _ _ a b | .brOnCastDescEqFail _ _ a b =>
    max (lowerDepth a) (lowerDepth b)
  | .arraySet a b c | .select a b c => max (lowerDepth a) (max (lowerDepth b) (lowerDepth c))
  | .struct _ fs => fieldsDepth fs
  | .structDesc d fs => max (lowerDepth d) (fieldsDepth fs)
  | .arrayFixed _ l | .throw _ l | .contBind _ _ l | .suspend _ l | .resume _ _ l => listDepth l
  | .resumeThrow _ _ _ l | .resumeThrowRef _ _ l | .switch _ _ l | .sequence l => listDepth l
  | .let_ _ v | .br _ v | .return_ v => optDepth v
  | .dispatch ix _ _ arms => max (lowerDepth ix) (labelledDepth arms)
  | .match_ s arms d => max (lowerDepth s) (max (matchArmsDepth arms) (blockDepth d))
  | .ifAnnotation _ t e => max (blockDepth t) (blockOptDepth e)

/-- The largest lowering depth in a list (`0` when empty). -/
def listDepth {ι : Type} : List (Instr ι) → Nat
  | [] => 0
  | i :: is => max (lowerDepth i) (listDepth is)

def optDepth {ι : Type} : Option (Instr ι) → Nat
  | none => 0
  | some i => lowerDepth i

def blockDepth {ι : Type} : Located (List (Instr ι)) → Nat
  | ⟨is, _⟩ => listDepth is

def blockOptDepth {ι : Type} : Option (Located (List (Instr ι))) → Nat
  | none => 0
  | some b => blockDepth b

def labelledDepth {ι : Type} : List (Ident × Located (List (Instr ι))) → Nat
  | [] => 0
  | (_, b) :: rest => max (blockDepth b) (labelledDepth rest)

def matchArmsDepth {ι : Type} : List (MatchPattern × Located (List (Instr ι))) → Nat
  | [] => 0
  | (_, b) :: rest => max (blockDepth b) (matchArmsDepth rest)

/-- Struct-literal fields; the shorthand `{x}` counts as the instruction `x`, of depth `1`. -/
def fieldsDepth {ι : Type} : List (Ident × Option (Instr ι)) → Nat
  | [] => 0
  | (_, none) :: rest => max 1 (fieldsDepth rest)
  | (_, some e) :: rest => max (lowerDepth e) (fieldsDepth rest)

def armsDepth {ι : Type} : List (TryCatchArm ι) → Nat
  | [] => 0
  | .mk _ _ _ b :: rest => max (blockDepth b) (armsDepth rest)

end

end Silmaril.Wasm.Wax.Full.Lower

module

public import Silmaril.Wasm.Wax.Syntax.Defs

@[expose] public section

/-! # Dispatch budgets for the Wax Core Fragment

Fuel bounds the length of a recursive call path. Siblings, probes and retries each
receive the same remaining fuel. Summing the child budgets therefore suffices.

An instruction pays for both `value` and `stmt`, since one can delegate to the other
on the same node. Blocks, calls and casts also pay for `labelled`, `callCode` or
`castValue`. A list pays for each `stmts` call, including the empty tail after a `let`.
Raw sugar pays for its expansion plus the two dispatches leading to it.
-/

namespace Silmaril.Wasm.Wax.Elab

mutual
/-- Budget for entering either `value` or `stmt` on the given syntax. -/
def instrFuel : Instr → Nat
  | .nop | .unreachable | .hole | .null | .get _ | .char _ | .string .. | .int _
  | .float _ | .structDefault _ => 2
  | .tee _ a | .test a _ | .nonNull a | .structGet a _ | .arrayDefault _ a | .unop _ a
  | .brIf _ a | .brTable _ _ a | .brOnNull _ a | .brOnNonNull _ a
  | .brOnCast _ _ a | .brOnCastFail _ _ a => 2 + instrFuel a
  | .structSet a _ b | .array _ a b | .arrayGet a b | .binop _ a b =>
    2 + instrFuel a + instrFuel b
  | .arraySet a b c | .select a b c => 2 + instrFuel a + instrFuel b + instrFuel c
  | .cast a _ => 3 + instrFuel a
  | .call f args | .tailCall f args => 3 + instrFuel f + bodyFuel args
  | .sequence es | .arrayFixed _ es => 2 + bodyFuel es
  | .struct _ fs => 2 + fieldsFuel fs
  | .let_ _ v | .br _ v | .return_ v => 2 + optFuel v
  | .block _ _ b => 3 + bodyFuel b
  | .loop _ _ b => 2 + bodyFuel b
  | .if_ _ _ c b e => 2 + instrFuel c + bodyFuel b + elseFuel e
  | .set _ none v => 2 + instrFuel v
  -- The expansion adds a plain set, a binary operator and a read.
  | .set _ (some _) v => 8 + instrFuel v
  -- The largest expansion adds loop, if, block, br and lists of lengths one and three.
  | .while_ _ c s b => 17 + instrFuel c + optFuel s + bodyFuel b

/-- Budget for `stmts`, including traversal of the list spine. -/
def bodyFuel : List Instr → Nat
  | [] => 1
  | e :: es => 1 + instrFuel e + bodyFuel es

def optFuel : Option Instr → Nat
  | none => 0
  | some e => instrFuel e

def elseFuel : Option (List Instr) → Nat
  | none => 0
  | some es => bodyFuel es

/-- A field shorthand elaborates as a read of the field name. -/
def fieldsFuel : List (String × Option Instr) → Nat
  | [] => 0
  | (_, none) :: fs => 2 + fieldsFuel fs
  | (_, some e) :: fs => instrFuel e + fieldsFuel fs
end

end Silmaril.Wasm.Wax.Elab

module

public import Silmaril.Wasm.Wax.Syntax.Defs

@[expose] public section

/-! # Boolean equality on the Wax Core Fragment AST

The fragment AST (`Silmaril.Wasm.Wax.Instr`) is a nested inductive, and the pinned toolchain
cannot derive `DecidableEq` for nested inductives. `beq` compares two instructions node by
node; `DecEq.Thms` proves it decides equality and installs the `DecidableEq` instances for
instructions, attributes, imports and module fields. The parser-commutation checkers
(`Fragment.Parse`) need them to compare parsed modules.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.DecEq

open Silmaril.Wasm.Wax

mutual
def beq (x y : Instr) : Bool :=
  match x with
  | .block a b c => match y with | .block a' b' c' => a == a' && b == b' && beqs c c' | _ => false
  | .loop a b c => match y with | .loop a' b' c' => a == a' && b == b' && beqs c c' | _ => false
  | .while_ a b c d => match y with | .while_ a' b' c' d' => a == a' && beq b b' && beqOpt c c' && beqs d d' | _ => false
  | .if_ a b c d e => match y with | .if_ a' b' c' d' e' => a == a' && b == b' && beq c c' && beqs d d' && beqOptList e e' | _ => false
  | .unreachable => match y with | .unreachable => true | _ => false
  | .nop => match y with | .nop => true | _ => false
  | .hole => match y with | .hole => true | _ => false
  | .null => match y with | .null => true | _ => false
  | .get a => match y with | .get a' => a == a' | _ => false
  | .set a b c => match y with | .set a' b' c' => a == a' && b == b' && beq c c' | _ => false
  | .tee a b => match y with | .tee a' b' => a == a' && beq b b' | _ => false
  | .call a b => match y with | .call a' b' => beq a a' && beqs b b' | _ => false
  | .tailCall a b => match y with | .tailCall a' b' => beq a a' && beqs b b' | _ => false
  | .char a => match y with | .char a' => a == a' | _ => false
  | .string a b => match y with | .string a' b' => a == a' && b == b' | _ => false
  | .int a => match y with | .int a' => a == a' | _ => false
  | .float a => match y with | .float a' => a == a' | _ => false
  | .cast a b => match y with | .cast a' b' => beq a a' && b == b' | _ => false
  | .test a b => match y with | .test a' b' => beq a a' && b == b' | _ => false
  | .nonNull a => match y with | .nonNull a' => beq a a' | _ => false
  | .struct a b => match y with | .struct a' b' => a == a' && beqInits b b' | _ => false
  | .structDefault a => match y with | .structDefault a' => a == a' | _ => false
  | .structGet a b => match y with | .structGet a' b' => beq a a' && b == b' | _ => false
  | .structSet a b c => match y with | .structSet a' b' c' => beq a a' && b == b' && beq c c' | _ => false
  | .array a b c => match y with | .array a' b' c' => a == a' && beq b b' && beq c c' | _ => false
  | .arrayDefault a b => match y with | .arrayDefault a' b' => a == a' && beq b b' | _ => false
  | .arrayFixed a b => match y with | .arrayFixed a' b' => a == a' && beqs b b' | _ => false
  | .arrayGet a b => match y with | .arrayGet a' b' => beq a a' && beq b b' | _ => false
  | .arraySet a b c => match y with | .arraySet a' b' c' => beq a a' && beq b b' && beq c c' | _ => false
  | .binop a b c => match y with | .binop a' b' c' => a == a' && beq b b' && beq c c' | _ => false
  | .unop a b => match y with | .unop a' b' => a == a' && beq b b' | _ => false
  | .let_ a b => match y with | .let_ a' b' => a == a' && beqOpt b b' | _ => false
  | .br a b => match y with | .br a' b' => a == a' && beqOpt b b' | _ => false
  | .brIf a b => match y with | .brIf a' b' => a == a' && beq b b' | _ => false
  | .brTable a b c => match y with | .brTable a' b' c' => a == a' && b == b' && beq c c' | _ => false
  | .brOnNull a b => match y with | .brOnNull a' b' => a == a' && beq b b' | _ => false
  | .brOnNonNull a b => match y with | .brOnNonNull a' b' => a == a' && beq b b' | _ => false
  | .brOnCast a b c => match y with | .brOnCast a' b' c' => a == a' && b == b' && beq c c' | _ => false
  | .brOnCastFail a b c => match y with | .brOnCastFail a' b' c' => a == a' && b == b' && beq c c' | _ => false
  | .return_ a => match y with | .return_ a' => beqOpt a a' | _ => false
  | .sequence a => match y with | .sequence a' => beqs a a' | _ => false
  | .select a b c => match y with | .select a' b' c' => beq a a' && beq b b' && beq c c' | _ => false
def beqs : List Instr → List Instr → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqs as bs
  | _, _ => false
def beqOpt : Option Instr → Option Instr → Bool
  | none, none => true
  | some a, some b => beq a b
  | _, _ => false
def beqOptList : Option (List Instr) → Option (List Instr) → Bool
  | none, none => true
  | some a, some b => beqs a b
  | _, _ => false
def beqInits : List (String × Option Instr) → List (String × Option Instr) → Bool
  | [], [] => true
  | (x, a) :: as, (y, b) :: bs => x == y && beqOpt a b && beqInits as bs
  | _, _ => false
end

end Silmaril.Wasm.Wax.Full.Fragment.DecEq

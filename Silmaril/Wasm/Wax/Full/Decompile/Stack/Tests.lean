module

import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Stack.Defs

/-! # Executable checks of typed expression recovery

Each test folds a function body with the validator-driven oracle and prints the forest as
`op(args)`, with `_` for each hole and `{…}` for structured bodies. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Stack.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Decompile.Fold

/-- A short mnemonic for the instructions used below. -/
def mnem : Instr → String
  | .localGet x => s!"get{x.toNat}"
  | .localSet x => s!"set{x.toNat}"
  | .localTee x => s!"tee{x.toNat}"
  | .intConst _ v => s!"{v.toNat}"
  | .intBinOp _ .add => "add"
  | .intBinOp _ .sub => "sub"
  | .call f => s!"call{f.toNat}"
  | .drop => "drop"
  | .unreachable => "unreachable"
  | .return_ => "return"
  | .block _ _ => "block"
  | .if_ _ _ _ => "if"
  | .br l => s!"br{l.toNat}"
  | .nop => "nop"
  | _ => "?"

mutual
partial def showTerm : Term → String
  | .node h k args bodies =>
    let ops := List.replicate k "_" ++ args.map showTerm
    let a := if ops.isEmpty then "" else "(" ++ ", ".intercalate ops ++ ")"
    let b := String.join (bodies.map fun b => "{" ++ showForest b ++ "}")
    mnem h ++ a ++ b
partial def showForest (ts : List Term) : String := "; ".intercalate (ts.map showTerm)
end

def i32 : ValType := .num (.int .i32)

/-- Function 0 is `[i32, i32] → [i32]` with body `body`; function 1 is `[] → []` (`nop`). -/
def m (body : Expr) (results : List ValType := [i32]) : Module :=
  { types := [⟨[⟨true, [], .func ⟨[i32, i32], results⟩⟩]⟩, ⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩]
    funcs := [Func.mk ⟨⟨0, by decide⟩⟩ [] body, Func.mk ⟨⟨1, by decide⟩⟩ [] [.nop]] }

def run (body : Expr) (results : List ValType := [i32]) : String :=
  match Stack.foldModule? (m body results) with
  | some (f :: _) => showForest f
  | _ => "failed"

def g (x : Fin (2 ^ 32)) : Instr := .localGet ⟨x⟩
def c (v : Nat) : Instr := .intConst .i32 (BitVec.ofNat 32 v)
def add : Instr := .intBinOp .i32 .add
def call1 : Instr := .call ⟨⟨1, by decide⟩⟩

-- Nested operands are recovered as one tree.
#guard run [g 0, g 1, add, c 1, add] == "add(add(get0, get1), 1)"
-- A statement between an operand and its consumer: the operand stays, and is a hole.
#guard run [g 0, call1, g 1, add] == "get0; call1; add(_, get1)"
-- `local.tee` and `drop`.
#guard run [g 0, .localTee ⟨⟨1, by decide⟩⟩, .drop, g 1] == "drop(tee1(get0)); get1"
-- Dead code after `unreachable`: its operands are holes (the polymorphic stack).
#guard run [.unreachable, add] == "unreachable; add(_, _)"
-- `return` takes the function's result.
#guard run [g 0, .return_, g 1, add] == "return(get0); add(_, get1)"
-- An `if` with a block type takes its condition; its bodies are read in their own scope.
#guard run [g 0, .if_ (.value i32) [g 1] [c 2]] == "if(get0){get1}{2}"
-- A `br` out of a `block` carries the block's result.
#guard run [.block (.value i32) [g 0, .br ⟨⟨0, by decide⟩⟩]] == "block{br0(get0)}"

end

end Silmaril.Wasm.Wax.Full.Decompile.Stack.Tests

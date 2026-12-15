module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Defs

/-! # The stateful dictionary in the packed Forth demo -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter

open Core
open ForthVM (Cell)

/-- Increment the global before testing the argument. -/
def word : Func :=
  ⟨⟨0⟩, [], [.globalGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .add, .globalSet ⟨0⟩,
    .localGet ⟨0⟩, .intTestOp .i32 .eqz, .if_ .empty [.unreachable] [],
    .localGet ⟨0⟩, .globalGet ⟨0⟩, .intBinOp .i32 .add]⟩

def module : Wasm.Module where
  types := [ForthLinked.wordSignature]
  globals := [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 0]⟩]
  funcs := [word]
  exports := [⟨"calls", .global ⟨0⟩⟩, ⟨"word", .func ⟨0⟩⟩]

/-- Core initialization allocates a temporary global before the live one. -/
def dictionary : ModuleInst where
  types := [ForthLinked.wordType]
  globals := [1]
  funcs := [0]
  exports := [⟨"calls", .global 1⟩, ⟨"word", .func 0⟩]

def global (n : Cell) : GlobalInst := ⟨⟨.var, .num (.int .i32)⟩, .i32 n⟩

def provider (n : Cell) : Store Nat where
  globals := [global 0, global n]
  funcs := [⟨ForthLinked.wordType, dictionary, .wasm word⟩]

def store (n : Cell) : Store Nat := ForthLinked.linked (provider n) 0

def answer (n x : Cell) : Result :=
  if x = 0 then .trap else .values [.i32 (x + (n + 1))]

/-- Trap after a write, underflow without a provider call, then two calls. -/
def queries : List Input := [(7, 0), (0x72, 7), (0x77, 7)]
def replies : List Reply := [.done .trap, .done (.values [.i64 (-2)]), .done (.values [.i64 12])]

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter

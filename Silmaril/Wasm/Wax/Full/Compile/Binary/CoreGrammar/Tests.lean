module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms

@[expose] public section

/-! # One nested body through the fragment theorem

`body1` is a `loop` with no block type, around a value `block` and a `br_if`. The `block` holds
an `if` with an else branch, `local.tee`, `global.get`, `call`, an `i64` operator and `drop`, then
an `if` with no else branch. `Frag.list body1` is decided; the bridge projection is computed;
`expr_core` then gives writer bytes in the Core grammar. This is a grammar check, not a
typing one: the body is not claimed to validate. -/

namespace Silmaril.Wasm.Wax.Full.Binary.CoreGrammar.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target

def body1 : List BInstr :=
  [.loop () none
    [.block () (some (.valType .i32))
      [.localGet 0,
       .if () (some (.valType .i32)) [.localGet 1, .localTee 2] [.globalGet 0, .call 3],
       .localGet 3, .localGet 3, .binOp (.i64 .add), .drop],
     .localGet 0,
     .if () none [.nop] [],
     .brIf 0]]

theorem frag_body1 : Frag.list body1 = true := by decide

theorem core_body1 : ∃ is, Bridge.toCoreInstrs body1 = .ok is := ⟨_, rfl⟩

theorem grammar_body1 : ∃ is b, Decode.Emits (Binary.expr body1) b ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all b is := by
  obtain ⟨is, h⟩ := core_body1
  obtain ⟨b, he, hg⟩ := expr_core frag_body1 h
  exact ⟨is, b, he, hg⟩

/-- Constants, including the all-ones `i32` pattern (signed `-1`) and an `i64` above `2 ^ 63`. -/
def body2 : List BInstr :=
  [.const (.i32 0xFFFFFFFF), .const (.i32 64), .binOp (.i32 .add), .drop,
   .const (.i64 0x8000000000000001), .drop]

theorem frag_body2 : Frag.list body2 = true := by decide

theorem grammar_body2 : ∃ is b, Decode.Emits (Binary.expr body2) b ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all b is := by
  obtain ⟨b, he, hg⟩ := expr_core (is := _) frag_body2 rfl
  exact ⟨_, b, he, hg⟩

/-- Float constants: `f32` and `f64` bit patterns, including a NaN pattern. -/
def body3 : List BInstr :=
  [.const (.f32 0x7FC00001), .drop, .const (.f64 0x3FF0000000000000), .drop]

theorem frag_body3 : Frag.list body3 = true := by decide

theorem grammar_body3 : ∃ is b, Decode.Emits (Binary.expr body3) b ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all b is := by
  obtain ⟨b, he, hg⟩ := expr_core (is := _) frag_body3 rfl
  exact ⟨_, b, he, hg⟩

end Silmaril.Wasm.Wax.Full.Binary.CoreGrammar.Tests

module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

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

/-- Untyped `select`, the four numeric conversions and `return_call`. -/
def body4 : List BInstr :=
  [.const (.i64 7), .i32WrapI64, .const (.i32 1), .const (.i32 0), .select none,
   .i64ExtendI32 .signed, .i32WrapI64, .i64ExtendI32 .unsigned, .drop,
   .const (.f64 0), .f32DemoteF64, .f64PromoteF32, .drop, .returnCall 0]

theorem frag_body4 : Frag.list body4 = true := by decide

/-- The production writer's exact bytes for `body4`. -/
theorem bytes_body4 : (Binary.run (Binary.expr body4)).map (·.bytes.toList) =
    .ok [0x42, 7, 0xA7, 0x41, 1, 0x41, 0, 0x1B, 0xAC, 0xA7, 0xAD, 0x1A,
      0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0xB6, 0xBB, 0x1A, 0x12, 0, 0x0B] := by
  kernel_rfl

/-- Those bytes are in the Core expression grammar at `body4`'s projection. -/
theorem grammar_body4 : ∃ is, Bridge.toCoreInstrs body4 = .ok is ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all
      [0x42, 7, 0xA7, 0x41, 1, 0x41, 0, 0x1B, 0xAC, 0xA7, 0xAD, 0x1A,
        0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0xB6, 0xBB, 0x1A, 0x12, 0, 0x0B] is := by
  obtain ⟨b, he, hg⟩ :=
    expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all) (is := _) frag_body4 rfl
  have hb : b = [0x42, 7, 0xA7, 0x41, 1, 0x41, 0, 0x1B, 0xAC, 0xA7, 0xAD, 0x1A,
      0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0xB6, 0xBB, 0x1A, 0x12, 0, 0x0B] := by
    have h := bytes_body4
    unfold Binary.run at h
    rw [he {}] at h
    simpa [Except.map] using h
  exact ⟨_, rfl, hb ▸ hg⟩

/-- `br_table` with a three-label vector and a default, inside two blocks. -/
def body5 : List BInstr :=
  [.block () none [.block () none [.localGet 0, .brTable [0, 1, 1] 0]]]

theorem frag_body5 : Frag.list body5 = true := by decide

/-- The production writer's exact bytes for `body5`. -/
theorem bytes_body5 : (Binary.run (Binary.expr body5)).map (·.bytes.toList) =
    .ok [0x02, 0x40, 0x02, 0x40, 0x20, 0, 0x0E, 3, 0, 1, 1, 0, 0x0B, 0x0B, 0x0B] := by
  kernel_rfl

/-- Those bytes are in the Core expression grammar at `body5`'s projection. -/
theorem grammar_body5 : ∃ is, Bridge.toCoreInstrs body5 = .ok is ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all
      [0x02, 0x40, 0x02, 0x40, 0x20, 0, 0x0E, 3, 0, 1, 1, 0, 0x0B, 0x0B, 0x0B] is := by
  obtain ⟨b, he, hg⟩ :=
    expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all) (is := _) frag_body5 rfl
  have hb : b = [0x02, 0x40, 0x02, 0x40, 0x20, 0, 0x0E, 3, 0, 1, 1, 0, 0x0B, 0x0B, 0x0B] := by
    have h := bytes_body5
    unfold Binary.run at h
    rw [he {}] at h
    simpa [Except.map] using h
  exact ⟨_, rfl, hb ▸ hg⟩

/-- Memory 0: a plain load, a narrow signed load, a plain store, a narrow store, `memory.size` and
`memory.grow`. -/
def body6 : List BInstr :=
  [.localGet 0, .load 0 { align := 4, offset := 8 } .i32,
   .localGet 0, .loadS 0 { align := 1, offset := 0 } .i64 .w8 .signed, .drop,
   .store 0 { align := 4, offset := 200 } .i32,
   .localGet 0, .localGet 1, .storeS 0 { align := 2, offset := 0 } .i32 .w16,
   .memorySize 0, .memoryGrow 0, .drop]

theorem frag_body6 : Frag.list body6 = true := by decide

/-- The production writer's exact bytes for `body6`. -/
theorem bytes_body6 : (Binary.run (Binary.expr body6)).map (·.bytes.toList) =
    .ok [0x20, 0, 0x28, 2, 8, 0x20, 0, 0x30, 0, 0, 0x1A, 0x36, 2, 0xC8, 0x01,
      0x20, 0, 0x20, 1, 0x3B, 1, 0, 0x3F, 0, 0x40, 0, 0x1A, 0x0B] := by
  kernel_rfl

/-- Those bytes are in the Core expression grammar at `body6`'s projection. -/
theorem grammar_body6 : ∃ is, Bridge.toCoreInstrs body6 = .ok is ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all
      [0x20, 0, 0x28, 2, 8, 0x20, 0, 0x30, 0, 0, 0x1A, 0x36, 2, 0xC8, 0x01,
        0x20, 0, 0x20, 1, 0x3B, 1, 0, 0x3F, 0, 0x40, 0, 0x1A, 0x0B] is := by
  obtain ⟨b, he, hg⟩ :=
    expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all) (is := _) frag_body6 rfl
  have hb : b = [0x20, 0, 0x28, 2, 8, 0x20, 0, 0x30, 0, 0, 0x1A, 0x36, 2, 0xC8, 0x01,
      0x20, 0, 0x20, 1, 0x3B, 1, 0, 0x3F, 0, 0x40, 0, 0x1A, 0x0B] := by
    have h := bytes_body6
    unfold Binary.run at h
    rw [he {}] at h
    simpa [Except.map] using h
  exact ⟨_, rfl, hb ▸ hg⟩

/-- Extended forms: a load from memory 1 with an offset of `2 ^ 32 + 8`, and `memory.size 1`. -/
def body7 : List BInstr :=
  [.localGet 0, .load 1 { align := 4, offset := 2 ^ 32 + 8 } .i32, .drop, .memorySize 1, .drop]

theorem fragM_body7 : FragM.list body7 = true := by decide

/-- `body7` is outside `Frag`: the universal theorem does not cover it. -/
theorem not_frag_body7 : Frag.list body7 = false := by decide

/-- The production writer's exact bytes for `body7`. -/
theorem bytes_body7 : (Binary.run (Binary.expr body7)).map (·.bytes.toList) =
    .ok [0x20, 0, 0x28, 0x42, 1, 0x88, 0x80, 0x80, 0x80, 0x10, 0x1A, 0x3F, 1, 0x1A, 0x0B] := by
  kernel_rfl

/-- Those bytes are in the Core expression grammar at `body7`'s projection, under `Forms.all`. -/
theorem grammar_body7 : ∃ is, Bridge.toCoreInstrs body7 = .ok is ∧
    Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all
      [0x20, 0, 0x28, 0x42, 1, 0x88, 0x80, 0x80, 0x80, 0x10, 0x1A, 0x3F, 1, 0x1A, 0x0B] is := by
  obtain ⟨b, he, hg⟩ := expr_coreM memForms_all (is := _) fragM_body7 rfl
  have hb : b = [0x20, 0, 0x28, 0x42, 1, 0x88, 0x80, 0x80, 0x80, 0x10, 0x1A, 0x3F, 1, 0x1A,
      0x0B] := by
    have h := bytes_body7
    unfold Binary.run at h
    rw [he {}] at h
    simpa [Except.map] using h
  exact ⟨_, rfl, hb ▸ hg⟩

/-! ### Per-body obligations for a two-function frame

Function 0 writes its declared local `x_2` (`local.tee`), reads it, and calls function 1;
function 1 reads its parameter. These are the bodies of a frame with declared locals and a call. -/

def code0 : Target.Code :=
  { locals := [.i32], body := [.localGet 0, .localTee 2, .localGet 2, .binOp (.i32 .add), .call 1] }

def code1 : Target.Code := { locals := [], body := [.localGet 0] }

theorem bodies_ok : ∀ c ∈ [code0, code1],
    Frag.list c.body = true ∧ ∃ e, Bridge.toCoreInstrs c.body = .ok e := by
  intro c hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨by decide, _, rfl⟩
  · exact ⟨by decide, _, rfl⟩

/-- `MultiFnFrame`'s `he`/`hb` for these two bodies, at `Forms.all`. -/
theorem frame_bodies_01 : ∃ bbs,
    List.Forall₂ (fun c bb => Decode.Emits (Binary.expr c.body) bb) [code0, code1] bbs ∧
      List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
        Silmaril.Wasm.Binary.Core.Expr Silmaril.Wasm.Binary.Core.Forms.all bb e)
        [code0, code1] bbs :=
  frame_bodies bodies_ok

/-- Their `hh` premise. -/
theorem hintFree_01 : ∀ c ∈ [code0, code1],
    Binary.hasHints c.body = false ∧ Target.attachHints [] c.body = .ok c.body :=
  fun c hc => Frag.hintFree (bodies_ok c hc).1

/-- Their projections mention no data index. -/
theorem dataIdxs_01 : ∀ c ∈ [code0, code1], ∀ e, Bridge.toCoreInstrs c.body = .ok e →
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs e = [] :=
  fun c hc _ he => Frag.dataIdxs (bodies_ok c hc).1 he

end Silmaril.Wasm.Wax.Full.Binary.CoreGrammar.Tests

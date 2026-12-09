module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # `WatProfile` and the type-only round trip are not vacuous

A module with a function type, a function `(i32) → i32` computing `local.get 0 + 1`, and an
export, satisfies the profile, so the canonical renderer prints it as text encoding it.

A type-only module with mixed numeric parameters and results is in `NumericTypeOnly`, so the
executable text round trip returns it exactly; the rendered text is pinned below. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.Example

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def incr : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[.num (.int .i32)], [.num (.int .i32)]⟩⟩]⟩]
  funcs := [⟨⟨⟨0, by decide⟩⟩, [], [.localGet ⟨⟨0, by decide⟩⟩, .intConst .i32 1, .intBinOp .i32 .add]⟩]
  exports := [⟨"incr", .func ⟨⟨0, by decide⟩⟩⟩]

theorem incr_profile : WatProfile incr := by
  refine ⟨?_, by simp [incr], by simp [incr], by simp [incr], by simp [incr], ?_, by simp [incr],
    by simp [incr], ?_⟩
  · intro rt hrt
    simp only [incr, List.mem_singleton] at hrt
    subst hrt
    refine ⟨by decide, fun st hst => ?_⟩
    simp only [List.mem_singleton] at hst
    subst hst
    exact ⟨by decide, by decide, by decide⟩
  · intro f hf
    simp only [incr, List.mem_singleton] at hf
    subst hf
    refine ⟨⟨true, [], _, rfl⟩, by decide, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.localGet _)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.intConst .i32 _)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.nullary (.intBinOp .i32 .add))
    simp at hi
  · intro e he
    simp only [incr, List.mem_singleton] at he
    subst he
    decide

theorem incr_render : ∃ x text, moduleSyntax? incr = some x ∧
    Binaryen.Toolkit.renderWatDocument? x = some text ∧ Text.Core.Encodes text incr :=
  renderModule_complete incr_profile

/-- A function returning float constants: `f32` negative zero, an `f32` NaN with the sign bit
and payload `1`, and an `f64` NaN with payload `1`. -/
def floats : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.float .f32), .num (.float .f32), .num (.float .f64)]⟩⟩]⟩]
  funcs := [⟨⟨⟨0, by decide⟩⟩, [], [.floatConst .f32 0x80000000#32, .floatConst .f32 0xFF800001#32,
    .floatConst .f64 0x7FF0000000000001#64]⟩]

theorem floats_profile : WatProfile floats := by
  refine ⟨?_, by simp [floats], by simp [floats], by simp [floats], by simp [floats], ?_,
    by simp [floats], by simp [floats], by simp [floats]⟩
  · intro rt hrt
    simp only [floats, List.mem_singleton] at hrt
    subst hrt
    refine ⟨by decide, fun st hst => ?_⟩
    simp only [List.mem_singleton] at hst
    subst hst
    exact ⟨by decide, by decide, by decide⟩
  · intro f hf
    simp only [floats, List.mem_singleton] at hf
    subst hf
    refine ⟨⟨true, [], _, rfl⟩, by decide, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.floatConst .f32 _)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.floatConst .f32 _)
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .leaf (.floatConst .f64 _)
    simp at hi

theorem floats_render : ∃ x text, moduleSyntax? floats = some x ∧
    Binaryen.Toolkit.renderWatDocument? x = some text ∧ Text.Core.Encodes text floats :=
  renderModule_complete floats_profile

/- The executable `#guard` checks the existing nonempty `incr` module. -/
#guard (canonicalReadback? incr).isSome

/-- `(type (func (param i32 f64 i64) (result f32 i32)))`, the only field of the module. -/
def mixedTypes : Wasm.Module :=
  typeOnlyModule [.num (.int .i32), .num (.float .f64), .num (.int .i64)]
    [.num (.float .f32), .num (.int .i32)]

theorem mixedTypes_numericTypeOnly : NumericTypeOnly mixedTypes := by
  refine ⟨_, _, ?_, ?_, by decide, by decide, rfl⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .i32
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .f64
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .i64
    simp at ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .f32
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .i32
    simp at ht

/-- Kernel-checked instance of the executable round trip through rendered WAT text. -/
theorem mixedTypes_canonicalReadback : canonicalReadback? mixedTypes = some mixedTypes :=
  numericTypeOnly_canonicalReadback mixedTypes_numericTypeOnly

/- Executable pins: the exact rendered text, the full lexer's reproduction of the canonical
tree, and the supported parser's result. -/
#guard (moduleSyntax? mixedTypes).bind Binaryen.Toolkit.renderWatDocument? ==
  some "(module (type (func (param i32 f64 i64) (result f32 i32))))"
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    "(module (type (func (param i32 f64 i64) (result f32 i32))))" == moduleSyntax? mixedTypes
#guard (canonicalReadback? mixedTypes).map (·.types) == some mixedTypes.types
#guard ((canonicalReadback? mixedTypes).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixedTypes).bind moduleSyntax? == moduleSyntax? mixedTypes

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.Example

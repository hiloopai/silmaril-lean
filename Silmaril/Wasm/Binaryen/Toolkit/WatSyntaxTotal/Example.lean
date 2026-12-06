module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # `WatProfile` is not vacuous

A module with a function type, a function `(i32) → i32` computing `local.get 0 + 1`, and an
export, satisfies the profile, so the canonical renderer prints it as text encoding it. -/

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

/- The executable `#guard` checks the existing nonempty `incr` module. -/
#guard (canonicalReadback? incr).isSome

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.Example

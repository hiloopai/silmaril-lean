module

import Silmaril.Wasm.Component.ForthEngine.Session.Thms
meta import Silmaril.Wasm.Component.ForthEngine.Session.Link
meta import Silmaril.Wasm.Component.ForthEngine.Emit

/-! # Import naming, method layout and scalar result interpretation -/

namespace Silmaril.Wasm.ForthEngineComponent.Checks
open Execution.ForthEngine Component.Reference.DirectLift

private meta def ws : Words.Table :=
  [⟨"/mod", "Arith/1", "/mod", ⟨2, 2⟩⟩, ⟨"count", "counter", "next!", ⟨0, 1⟩⟩,
   ⟨"check", "Arith/1", "assert", ⟨1, 0⟩⟩]

#guard providers ws = [("dict-0", "Arith/1"), ("dict-1", "counter")]
#guard !(wrap ws true .empty).isOk
#guard !(wrap (ws ++ ws) false .empty).isOk
#guard (link? ws true {} []).isNone
#guard (link? [] false {} []).isNone

example : Reports (Method.call .step).export_
    (.resolved (some [.int .s32 (-7)])) (.values [.i32 (-7)]) :=
  (reports_status _ rfl _ _).mpr rfl

example : Reports (Method.call .peek).export_
    (.resolved (some [.int .s64 4294967295])) (.values [.i64 0xffffffff]) :=
  (reports_peek _ _).mpr rfl

example : Reports (Method.call .peek).export_
    (.resolved (some [.int .s64 (-1)])) (.values [.i64 (-1)]) :=
  (reports_peek _ _).mpr rfl

end Silmaril.Wasm.ForthEngineComponent.Checks

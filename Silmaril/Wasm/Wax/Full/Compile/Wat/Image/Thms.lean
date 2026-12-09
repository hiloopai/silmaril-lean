module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Defs

public section

/-! # The Core 3.0 lexical reading of a rendering: soundness -/

namespace Silmaril.Wasm.Wax.Full.Wat

open Silmaril.Formats.SExpEncoding

/-- A reading is a derivation in the formal Core 3.0 lexical grammar. -/
theorem coreReading_sound {s : String} {x : Reading} (h : coreReading s = some x) :
    Wat.sexpWat .core3 s x :=
  Wat.sexpWat_of_fullExec h

/-- The reading of a rendered module is a derivation of that rendering. -/
theorem imageOf_sound {mode : Mode} {m : Target.Text.Module} {x : Reading}
    (h : imageOf mode m = .ok (some x)) :
    ∃ s, renderModule mode m = .ok s ∧ Wat.sexpWat .core3 s x := by
  unfold imageOf at h
  cases hr : renderModule mode m with
  | error e => simp [hr] at h
  | ok s =>
    have h' : coreReading s = some x := by
      simpa [hr, bind, Except.bind, pure, Except.pure] using h
    exact ⟨s, rfl, coreReading_sound h'⟩

end Silmaril.Wasm.Wax.Full.Wat

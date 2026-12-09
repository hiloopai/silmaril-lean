module

public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer

@[expose] public section

/-! # Wax full lowering: the Core 3.0 lexical reading of a rendering

`coreReading s` reads a rendering with the repository's checked WAT lexer and bracketer,
`Formats.SExpEncoding.Wat.sexpWatFullExec?` with the Core 3.0 profile. Every reading
it returns satisfies the formal lexical grammar `sexpWat .core3`
(`Image.Thms.coreReading_sound`). In that grammar an annotation `(@id …)` is
whitespace, so the `(@metadata.code.…)` hints of a plain rendering, and every Wax
extension of a wax-mode rendering, are absent from the reading.

`imageOf mode m` is the reading of `renderModule mode m`. The tests in
`Wat.ModuleTests` show, for complete modules:
- the plain renderings have a Core 3.0 reading;
- removing the hints (`Hints.stripHints`) does not change it;
- the wax-mode rendering of a module with an alias has a different reading, so it is not
  Core WAT.
-/

namespace Silmaril.Wasm.Wax.Full.Wat

open Silmaril.Formats.SExpEncoding

abbrev Reading := Formats.SExpEncoding.SExp

/-- The formal lexer's Core 3.0 reading of a text. -/
def coreReading (s : String) : Option Reading := Wat.sexpWatFullExec? .core3 s

/-- The Core 3.0 reading of a module's rendering. -/
def imageOf (mode : Mode) (m : Target.Text.Module) : Except String (Option Reading) := do
  pure (coreReading (← renderModule mode m))

end Silmaril.Wasm.Wax.Full.Wat

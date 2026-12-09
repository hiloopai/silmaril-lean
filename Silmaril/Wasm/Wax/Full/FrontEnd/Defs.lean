module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Preprocess.Defs

@[expose] public section

/-! # The Wax front end

The steps the `wax` 0.3.0 driver (`src/bin/main.ml`, `wax_to_wat` and its siblings) runs on Wax
source before typing:

1. `Wax_parser.parse_from_string`: strict UTF-8 decoding, lexing and parsing (`parseBytes`);
2. `specialize_wax`: `-D` specialization (`specialize`), skipped when there are no bindings.

Typing reads the `-X` features (`Options.featureEnabled`) next, and that step belongs to the
lowering. The result is the module the typer receives.
-/

namespace Silmaril.Wasm.Wax.Full

/-- Why the front end rejected an input. -/
inductive FrontEndError where
  /-- A malformed UTF-8, lexical or syntax error, located in the source. -/
  | parse (e : ParseError)
  /-- A `-D` value of the wrong kind for a condition that uses it (`Cond_specialize.eval`). -/
  | specialize (message : String)
  deriving DecidableEq, Repr, Inhabited

/-- Parse Wax source bytes, then specialize its conditionals under `o.defines`. -/
def frontEnd (o : Options) (b : ByteArray) : Except FrontEndError (Module Loc) := do
  let m ← (parseBytes b).mapError .parse
  (specialize o.defines m).mapError .specialize

/-- `frontEnd` on a string. -/
def frontEndString (o : Options) (s : String) : Except FrontEndError (Module Loc) :=
  frontEnd o s.toUTF8

end Silmaril.Wasm.Wax.Full

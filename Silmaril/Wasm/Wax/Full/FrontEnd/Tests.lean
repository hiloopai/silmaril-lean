module

import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # Front-end tests

Parsing followed by `-D` specialization, as the `wax` 0.3.0 driver runs them. The expected
outcomes match `wax f.wax -f wax -D …` on the same sources.
-/

namespace Silmaril.Wasm.Wax.Full.FrontEndTests

open Silmaril.Wasm.Wax.Full

/-- A module with a field-level and a statement-level conditional. -/
def src : String :=
  "#[if(debug)] { fn d() {} } #[else] { fn r() {} }\n" ++
  "fn f() { #[if(v >= (1, 2, 0))] { nop; } }\n"

/-- The names of the module's functions, in order. -/
def funcs (m : Module Loc) : List String :=
  m.filterMap fun f => match f.desc with
    | .func n .. => some n.desc
    | _ => none

/-- The number of statements in the body of the function named `f`. -/
def bodyLen (m : Module Loc) : Option Nat :=
  m.findSome? fun f => match f.desc with
    | .func n _ _ (_, b) _ => if n.desc == "f" then some b.length else none
    | _ => none

/-- Run the front end with some `-D` arguments (as given on the command line). -/
def run (defines : List String) : Except FrontEndError (Module Loc) := do
  let ds ← (defines.mapM parseDefine).mapError .specialize
  frontEndString { defines := ds } src

-- No bindings: the conditionals are kept as parsed.
#guard (match run [] with
  | .ok m => funcs m == ["f"] && bodyLen m == some 1
  | .error _ => false)
-- `-D debug -D v=1.2.3`: both conditionals are determined and spliced.
#guard (match run ["debug", "v=1.2.3"] with
  | .ok m => funcs m == ["d", "f"] && bodyLen m == some 1
  | .error _ => false)
-- `-D debug=false -D v=1.1.9`: the else branch and an empty body.
#guard (match run ["debug=false", "v=1.1.9"] with
  | .ok m => funcs m == ["r", "f"] && bodyLen m == some 0
  | .error _ => false)
-- `-D debug=s` (a string used as a boolean) is an error.
#guard (match run ["debug=s"] with
  | .error (.specialize _) => true
  | _ => false)
-- A syntax error is reported before any specialization.
#guard (match frontEndString { defines := [("debug", .bool true)] } "fn f( {" with
  | .error (.parse _) => true
  | _ => false)

end Silmaril.Wasm.Wax.Full.FrontEndTests

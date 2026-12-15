module

import Silmaril.Wasm.Wat.Quote.Elab
import Silmaril.Wasm.Wat
meta import Silmaril.Wasm.Validation.Check.Validate

namespace Silmaril.Wasm.Wat.Quote.Tests

-- Ordinary and raw multiline literals agree. WAT names stay in WAT scope.
example (x : Nat) :
    (x, wat% r#"(func (export "id") (param $x i32)
                     (result i32) local.get $x)"#) =
    (x, wat3! "(func (export \"id\") (param i32) (result i32) local.get 0)") := rfl

-- The explicit table and element segment preserve the non-nullable element type.
example : wat3! "(table funcref (elem func))" =
    wat% "(table 0 0 funcref) (elem (table 0) (i32.const 0) (ref func))" := rfl

/-- error: wat%: WAT module syntax not recognised (outside the certified Core 3.0 text elaborator) -/
#guard_msgs in
#check wat% "(table funcref (elem func))"

-- Parsing is separate from validation. Duplicate exports are a migration hazard.
def duplicate := wat% r#"(module (func (export "f")) (memory (export "f") 0))"#
#guard duplicate.exports.length == 2
#guard (Validation.validate? duplicate).isNone
#guard (Validation.validate? (wat% "(func (result i32))")).isNone

/-- error: WAT at character 28: duplicate export name 'f' -/
#guard_msgs in
#check wat3! r#"(module (func (export "f")) (memory (export "f") 0))"#

/-- error: wat%: malformed WAT: lexical or bracket syntax -/
#guard_msgs in
#check wat% "(module"

/-- error: WAT at character 0: unterminated '(' -/
#guard_msgs in
#check wat3! "(module"

/-- error: wat%: WAT module syntax not recognised (outside the certified Core 3.0 text elaborator) -/
#guard_msgs in
#check wat% "(module (func local.get $missing))"

/-- error: WAT at character 24: unknown local identifier $missing -/
#guard_msgs in
#check wat3! "(module (func local.get $missing))"

/-- error: wat%: expected a string literal. For dynamic input use Tools.Parse.textModule. -/
#guard_msgs in
#check wat% ("(module" ++ ")")

/-- error: wat%: expected a string literal. For dynamic input use Tools.Parse.textModule. -/
#guard_msgs in
#check wat% s!"(func i32.const {1})"

end Silmaril.Wasm.Wat.Quote.Tests

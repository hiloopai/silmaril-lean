module

import Silmaril.Logic.Lem.Sugar.Examples.Defs
meta import Silmaril.Logic.Lem.Sugar.Examples.Defs

/-! # Parsed Lem expressions, evaluated after lowering -/

namespace Silmaril.Logic.Lem.Sugar.Tests
open Core Examples Pattern
attribute [local instance] TypeModel.unit

private def bs (s : String) (rev := false) : Option (List Bool) := (run s (.list .bool) rev).toOption
private def b (s : String) : Option Bool := (run s .bool).toOption

private def set (s : String) : Option (List Bool) := do
  let f ← (run s (setTy .bool)).toOption
  return [f false, f true]

private def rejects {α : Type} (out : Result α) (reason : String) : Bool :=
  match out with
  | .error d => d.message == reason && d.span.start.line == 1
  | .ok _ => false

#guard bs "[]" == some []
#guard bs "[true; false; true;]" == some [true, false, true]
#guard set "{}" == some [false, false]
#guard set "{false; false; true}" == some [true, true]
#guard set "{false; false}" == some [true, false]

-- Dependent second domain, duplicates and an empty segment.
private def nested := "[y | forall (xs MEM [[true; false]; []; [true; true]]) (y MEM xs) | true]"
#guard bs nested == some [true, false, true, true]
#guard bs "[x | forall ([x] MEM [[true]; []; [true; false]; [false]]) | true]" == some [true, false]
#guard bs "[x | forall ((x,y) MEM [(false,true); (true,false); (false,true)]) | y]" == some [false,false]
#guard rejects (run "[x | forall x | true]" (.list .bool)) "list comprehension requires MEM binders"
#guard rejects (run "[x | forall (x IN {true}) | true]" (.list .bool)) "list comprehension requires MEM binders"
#guard (parse "[x | x]").toOption.isNone
#guard rejects (run "forall (x MEM [true]) (x MEM [x]). x" .bool)
  "duplicate comprehension or quantifier binding"
#guard (bs "[x | forall (x MEM [y]) (y MEM [true]) | true]").isNone
#guard (bs "[x | forall (x MEM [x]) | true]").isNone

#guard set "{x | x}" == some [false, true]
#guard set "{x | forall x | true}" == some [true, true]
#guard set "{x | forall (x MEM [true; true; false]) | x}" == some [false, true]
#guard (set "{x | y}").isNone
#guard b "forall (true MEM [false]). false" == some true
#guard b "exists (true MEM [false]). true" == some false
#guard b "exists (xs MEM [[false]; [true]]) (x MEM xs). x" == some true
#guard b "forall (x MEM [true; false]). x" == some false
#guard b "not false" == some true
#guard b "true && false" == some false
#guard b "false || true" == some true
#guard b "false --> false" == some true
#guard b "true <-> false" == some false
#guard b "xor false true" == some true

-- The two schemes specialize different type parameters at the first bind.
private def block := "do M xs <- [[true;false];[true]]; y <- xs; in [y;y] end"
#guard bs block == some [true, true, false, false, true, true]
#guard bs block true == bs block
#guard bs "do M in [true;false] end" == some [true,false]
#guard bs "do M (x,y) <- [(true,false)]; x <- [y]; in [x] end" == some [false]
#guard bs "do M x <- [true]; in x end" == none
#guard rejects (run "do M true <- [false]; in [true] end" (.list .bool)) "do pattern requires coverage"
#guard rejects (run "do Other in [true] end" (.list .bool)) "expected a module with unary t, return and bind"

end Silmaril.Logic.Lem.Sugar.Tests

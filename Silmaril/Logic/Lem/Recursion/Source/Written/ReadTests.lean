module

import Silmaril.Logic.Lem.Recursion.Source.Written.Read
import Silmaril.Logic.Lem.Recursion.Source.Tests
meta import Silmaril.Logic.Lem.Recursion.Source.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Source.Tests

/-! # Full Standard files with an earlier helper, grouped equations and later claims -/

namespace Silmaril.Logic.Lem.Recursion.Source.Written

private abbrev twins : Signature 0 2 := ⟨fun _ => .list .bool, fun _ => .bool⟩

example : (twins.symbolEq _ (.fn 0) (.fn 1)).isSome = false := by decide +kernel

private def checkAll (t : Surface.Target) (text : String) (expected : List Bool) : Bool :=
  match Lem.Standard.linkSources t [("positions.lem", text)] with
  | .error _ => false
  | .ok d =>
    ((standardReader d.prepared).files? d.development.files rfl).isSome &&
      d.development.claims.map (·.run) == expected

#guard [Surface.Target.hol, .isabelle].all fun t =>
  checkAll t (Tests.alternating ++ "
    assert even : at_even [true; false; true]
    assert later : at_even [true; true; false]") [true, false] &&
  checkAll t (Tests.delegated ++ "
    assert run : relay [true; true]
    assert stop : every [false; true]") [true, false]

end Silmaril.Logic.Lem.Recursion.Source.Written

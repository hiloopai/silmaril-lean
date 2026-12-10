module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # A parsed case distinction inside a restricted quantifier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Examples

def sources : Elaboration.Sources := [("test.lem",
  "assert hit : exists (x MEM [false; true]). match x with false -> false | true -> true end")]

end Silmaril.Logic.Lem.Standard.Examples

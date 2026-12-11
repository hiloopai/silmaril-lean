module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Two restricted claims over an imported list -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Examples

def sources : Elaboration.Sources := [
  ("test.lem", "import Bits
    assert hit : exists (x MEM Bits.flags). match x with false -> false | true -> true end
    assert miss : forall (x MEM Bits.flags). x"),
  ("bits.lem", "let flags = [false; true]")]

end Silmaril.Logic.Lem.Standard.Examples

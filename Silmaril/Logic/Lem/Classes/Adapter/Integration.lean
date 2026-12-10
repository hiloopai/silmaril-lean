module

import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Overloads with a different component's primitive model and literal checker -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Integration
open Core

private def run (t : Surface.Target) : Elaboration.Check (List Bool) := do
  let D := Library.Scalar.types .unit
  let combined := (Library.Adapter.adapter t .unit).combine (adapter t D) rfl
  let files := [
    ("sized.lem", "open import Num String
      class (Size 'a) val size : 'a -> nat end
      instance (Size string) let size = stringLength end
      val shorter : forall 's. Size 's => 's -> 's -> bool
      let shorter x y = natLess (size x) (size y)"),
    ("string.lem", "val stringLength : string -> nat"),
    ("num.lem", "val natLess : nat -> nat -> bool")]
  let client ← Elaboration.parseSources [("use.lem", "import Sized
    assert utf8 : Sized.shorter \"a\" \"é\"
    assert empty : Sized.shorter \"x\" \"\"
    assert direct : Num.natLess (Sized.size \"\") (Sized.size \"abc\")")]
  (Elaboration.linkSourcesWith _ D combined.hooks files).bind fun b =>
    (Elaboration.linkAfter combined.hooks b.development client).map fun dev => dev.claims.map Elaboration.Claim.run

#guard (run .hol).toOption == some [true, false, true]
#guard (run .isabelle).toOption == some [true, false, true]

end Silmaril.Logic.Lem.Classes.Adapter.Integration

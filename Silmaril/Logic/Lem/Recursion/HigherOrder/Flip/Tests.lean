module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Whole
meta import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.File
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Import the certified file and call its higher-order definition -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
open scoped Shallow

-- The lexical reference cannot be read without its preceding symbol.
example (isa : Bool) :
    (read? (start (target isa)) (scope (target isa) false) (binding false) [] .bool .bool
      (signature (target isa) false)
      (Elaboration.synth (start (target isa)) (scope (target isa) false).visible [] 32)).isNone := by
  cases isa <;> lem_rfl

private def client := lem_files% ["client.lem" =>
  "import Flip\nassert first : if Flip.flip false then false else true\nassert second : Flip.apply Flip.flip true"]

private def answers (isa : Bool) :=
  (Elaboration.linkAfter {} (development isa) client.val).toOption.map
    fun b => b.claims.map Elaboration.Claim.run

#guard answers false == some [true, false]
#guard answers true == some [true, false]

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip

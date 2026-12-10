module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Signed imports, local shadowing and constrained tuple domains -/

namespace Silmaril.Logic.Lem.Classes.Adapter.KeyTests

private def source := "
class (Tag 'a)
  val tag [`which`] : 'a -> bool
  val readTag : (bool * bool * 'a) -> bool
end
instance forall 'a 'b. (Tag ('a * 'b))
  let tag x = false
  let readTag x = false
end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c))
  let tag x = true
  let readTag x = true
end
val group [`score`] : forall 'a. Tag 'a => ('a * bool * 'a) -> bool
let group (x, b, y) = tag x

val nested : bool * (bool * bool)
let nested = (true,(true,true))
val flat : bool * bool * bool
let flat = (true,true,true)

val use : (bool * (bool * bool)) -> bool
let use x = which x
val ret : bool -> (bool * bool * bool)
let ret b = (b,b,b)
"

private def run (t : Surface.Target) (extra : String) : Elaboration.Check (List Bool) :=
  (Standard.linkSources t [("t.lem", source), ("u.lem", "open import T " ++ extra)]).map
    fun d => d.development.claims.map Elaboration.Claim.run

private def calls := "
assert a : tag flat
assert b : which T.nested
assert c : readTag (true,true,flat)
assert d : readTag (true,true,nested)
assert e : score (flat,true,flat)
assert f : group (nested,true,nested)
assert g : use nested
assert h : which (ret true)
assert i : let x = flat in let x = nested in which x
assert j : tag (nested : bool * (bool * bool))
"

private def conflicts := [
  "score (flat,true,nested)",
  "readTag (true,(true,nested))",
  "which (nested : bool * bool * bool)",
  "which ((ret true) : bool * (bool * bool))",
  "which (if true then flat else nested)",
  "tag ((true,(true,true)) : bool * bool * bool)"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t calls).toOption == some [true,false,true,false,true,false,false,true,false,false] &&
  conflicts.all fun c => !(run t ("assert bad : " ++ c)).isOk

end Silmaril.Logic.Lem.Classes.Adapter.KeyTests

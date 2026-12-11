module

import Silmaril.Logic.HOL4.FromLem.Shared.Tests
import Silmaril.Logic.HOL4.FromLem.Shared.WholeTests
import Silmaril.Logic.HOL4.FromLem.Shared.Thms
import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.HOL4.FromLem.Shared.Tests
meta import Silmaril.Logic.HOL4.FromLem.Shared.WholeTests
meta import Silmaril.Logic.HOL4.FromLem.Shared.Thms
meta import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Exercise the finite compiler and export the exact source texts for native replay. -/

open Silmaril.Logic
open HOL4.FromLem.Shared

private def check {t reg w fs} (b : Lem.Elaboration.Build t reg w fs)
    (decls uses : Nat) (eqs goals : List Nat) : Bool :=
  if ok : recognized b then
    letI := equality ok
    let L := (prepare b HOL4.FromLem.Family.Generated.library).val
    let out := compile L
    let actual := (out.equations.map Prod.snd ++ out.goals.map Prod.snd).flatMap
      (fun row => (occurrences row.2).map (·.key))
    (slots b).length == decls && actual.length == uses &&
      actual == (used b).attach.map (fun k => (L k).key) &&
      out.equations.map (fun x => x.2.1) == eqs &&
      out.goals.map (fun x => x.2.1) == goals
  else false

private def replay (dir : String) (files : Lem.Elaboration.Sources)
    (decls uses : Nat) (eqs goals : List Nat) : IO Unit := do
  let .ok p := Lem.Standard.linkSources .hol files | throw (IO.userError "link failed")
  unless check p.development decls uses eqs goals do
    throw (IO.userError "unexpected HOL4 declarations or rows")
  for (name, body) in files do
    IO.FS.writeFile (System.FilePath.mk dir / name) body
  IO.println s!"Checked {uses} occurrences of {decls} HOL4 declarations in {eqs.length} equation and {goals.length} claim rows."

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a replay directory")
  replay dir Tests.sources 9 23 [1, 1] [1, 1, 0, 0]
  replay dir WholeTests.sources 4 10 [1] [1, 0, 0]

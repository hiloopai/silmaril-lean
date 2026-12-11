module

import Silmaril.Logic.HOL4.FromLem.Shared.Tests
import Silmaril.Logic.HOL4.FromLem.Shared.Thms
import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.HOL4.FromLem.Shared.Tests
meta import Silmaril.Logic.HOL4.FromLem.Shared.Thms
meta import Silmaril.Logic.HOL4.FromLem.Family.Generated.Thms
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Exercise the finite compiler and export the exact source texts for native replay. -/

open Silmaril.Logic
open HOL4.FromLem.Shared

private def keys {O n} {S : HOL4.Signature O} {Γ : List (HOL4.Ty O n)} {a} :
    HOL4.Term S Γ a → List HOL4.QName
  | .var _ | .bool _ => []
  | .const c _ => [c.key]
  | .app f x | .eq f x => keys f ++ keys x
  | .lam _ t | .choice t => keys t

private def check {t reg w fs} (b : Lem.Elaboration.Build t reg w fs) : Bool :=
  if ok : recognized b then
    letI := equality ok
    let L := allocate b HOL4.FromLem.Family.Generated.library
    let out := compile L
    let actual := (out.equations.map Prod.snd ++ out.goals.map Prod.snd).flatMap (fun row => keys row.2)
    (slots b).length == 9 && actual.length == 23 &&
      actual == (used b).attach.map (fun k => (L k).key) &&
      out.equations.map (fun x => x.2.1) == [1, 1] &&
      out.goals.map (fun x => x.2.1) == [1, 1, 0, 0]
  else false

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a replay directory")
  let .ok p := Lem.Standard.linkSources .hol Tests.sources | throw (IO.userError "link failed")
  unless check p.development do throw (IO.userError "unexpected HOL4 declarations or rows")
  for (name, body) in Tests.sources do
    IO.FS.writeFile (System.FilePath.mk dir / name) body
  IO.println "Checked 23 occurrences of 9 HOL4 declarations in 2 equations and 4 claims."

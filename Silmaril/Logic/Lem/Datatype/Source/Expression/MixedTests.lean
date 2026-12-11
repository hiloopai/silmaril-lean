module

import Silmaril.Logic.Lem.Datatype.Source.Expression.Standard
import Silmaril.Logic.Lem.Pattern.Source.Standard
meta import Silmaril.Logic.Lem.Datatype.Source.Expression.Standard
meta import Silmaril.Logic.Lem.Pattern.Source.Standard

/-! # A pattern child of a record field, with a selector under a local binder -/

namespace Silmaril.Logic.Lem.Datatype.Source.Expression.MixedTests
open Core Elaboration Reconstruction.Expression

private def sources : Sources := [("test.lem", "
  type row 'a = <| value : 'a; flag : bool |>
  let r = <| value = true; flag = false |>
  assert nested : (<| r with flag = match (r,false) with (x,y) -> x.value end |>).flag")]

private def trial (t : Surface.Target) : Option (Bool × Bool × Bool × Bool) := do
  let .ok d := Standard.linkSources t sources | none
  let w := d.development.world
  let p := d.prepared
  let hr := d.development.files.extension.rules_eq
  let hd := d.development.files.extension.types_eq
  let some u := d.development.claim? ["Test", "nested"] | none
  let c := standardRuntime p (.refl _) w hr hd
  let row := records (ps := []) c u.scope
  let pat := Pattern.Source.standard p (.refl _) w hr hd u.scope [] p.hooks
  let joined := Read.read w u.scope _ _ (row.sum pat).step 16 [] Fin.elim0 u.source.val u.term
  let some z := joined | none
  let _ := w.types
  let _ := z.lowers (Licensed.sum (licensed (ns := u.scope) (ps := []) c)
    (Pattern.Source.standard_licensed p (.refl _) w hr hd u.scope []))
  let _ := z.eval (δ := Fin.elim0) (w.dataIncludes hr rfl).agrees (w.listsIncludes hr rfl).agrees
    (Realizes.sum (realizes_runtime (ps := []) (ns := u.scope) c Fin.elim0)
      (Pattern.Source.realizes (ps := []) (R := Pattern.Source.resolver p (.refl _) w hr hd u.scope [])
        (w.listsIncludes hr rfl) Fin.elim0))
  let alone := (Read.read w u.scope _ _ row.step 16 [] Fin.elim0 u.source.val u.term).isSome
  let arms := (Read.read w u.scope _ _ pat.step 16 [] Fin.elim0 u.source.val u.term).isSome
  return (joined.isSome, alone, arms, u.run)

#guard trial .hol == some (true, false, false, true)
#guard trial .isabelle == some (true, false, false, true)

end Silmaril.Logic.Lem.Datatype.Source.Expression.MixedTests

module

import Silmaril.Logic.Lem.Pattern.Partial.Pats3
import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Defs
meta import Silmaril.Logic.Lem.Pattern.Partial.Pats3
meta import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Report.Defs

/-! # Original local functions and tuple lets under reduced imports

Bindings from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
tests/backends/{exps,coq_exps_test,pats3}.lem and tests/ident_backend/basic_exprs.lem.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Pattern.Source.Guard.LocalTests
open Elaboration Reconstruction.Expression.Read

private def original := "open import Pervasives_extra
let test20 = let (x,y) = ((2:nat),3) in x+y
let test22 = let f (x,y) z = x + y + z in f (1,2) (3:nat)
let y = let (x, y) = ((2:nat), 3) in x + y
let z = let f x = (x, (x + (1:nat)), (x + 3)) in f 1
let test31 = let x _ = (1:nat) in x
let test32 = let x _ x = (1:nat) in x
let test63 = let x _ : nat = (1:nat) in x
let test34 = let (x, y) = (2, (3 : nat)) in x + y
let test35 = let f x = x+x in f (2 : nat)
let test36 = let f [x] = x+x in f [(3:nat)]
let test37 = let f ((x, y) as z) = x+y in f (2, (3:nat))"

private def summary (rows : List Reconstruction.Whole.JobResult) : Nat × List Key :=
  let root := rows.filter fun a => a.filename == "trial.lem"
  (root.length, (root.filter (!·.accepted)).map fun a => match a.job with
    | .definition k .. => k
    | _ => [])

private def check (target : Surface.Target) : Bool := Id.run do
  let .ok root := parseSources [("trial.lem",original)] | return false
  let fs := Partial.Pats3.files.val ++ root
  let .ok p := Standard.prepare target fs | return false
  let hooks := p.parameterHooks
  let .ok b := linkFilesWith _ _ hooks fs | return false
  let inc := Partial.Parameter.component p.patterns p.rules p.types
  let grant := Completion.parameter (Component.refl (D := p.types) p.parameterRules).rules
  let base := Combined.Guarded.expressionsWith p inc 64 hooks
  let here := fun file => Completion.Scoped.reader p inc file base.install hooks grant none 64
  let strict := summary (base.report b rfl rfl)
  return strict == (11, [["Trial", "test36"]]) &&
    summary ((here "elsewhere.lem").report b rfl rfl) == strict &&
    summary ((here "trial.lem").report b rfl rfl) == (11, [])

#guard check .hol && check .isabelle

end Silmaril.Logic.Lem.Pattern.Source.Guard.LocalTests

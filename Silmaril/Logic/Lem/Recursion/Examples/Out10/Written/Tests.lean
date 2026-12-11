module

import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Read
meta import Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # A nominal traversal under the policy for refuted reductions -/

namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Tests
open Elaboration
open scoped Shallow
set_option Elab.async false
set_option maxRecDepth 60000

private def input := lem_files% [
  "bits.lem" => "let rec any (xs : list bool) : bool =
    match xs with [] -> false | x :: ys -> if x then true else any ys end",
  "out10.lem" => "import Bits
type term = Var of bool | Lam of bool * term | App of term * term
let (=) x y = if x then y else if y then false else true
let rec free (k:bool) (u:term) : bool =
  match u with
  | Var x -> x=k
  | Lam x t -> if x=k then false else free k t
  | App l r -> if free k l then true else free k r
  end
assert blocked : free true (Lam true (Var true))
assert left : Bits.any [free true (App (Var true) (Var false))]
assert right : free false (App (Var true) (Lam true (Var false)))"]

private def check (t : Surface.Target) : Check (List Bool × List (List String × Nat)) :=
  (Standard.prepare t input.val).bind fun p =>
    (linkFilesWith _ _ (adapter p).hooks input.val).map fun b =>
      let rd := withOrdinary p
      let sites := (CrossTarget.Scheduled.sites b.files).filterMap fun z =>
        if (rd.install (z.through.rules_eq.symm.trans b.files.extension.rules_eq)
            (z.through.types_eq.symm.trans b.files.extension.types_eq) z.install).isSome then
          some (z.pub.values, (Reconstruction.Whole.operands z.decl.val).length)
        else none
      (b.claims.map Claim.run, sites)

theorem matched (isa : Bool) :
    ((check (if isa then .isabelle else .hol)).map Prod.snd) = .ok [(["any"], 1), (["free"], 1)] := by
  cases isa <;> lem_rfl

#guard [.isabelle, .hol].all (fun t => (check t).toOption.map Prod.fst == some [false, true, true])

private def bad := lem_files% ["out10.lem" => "
type term = Var of bool | Lam of bool * term
let rec free (k:bool) (u:term) : bool =
  match u with Var x -> x | Lam x t -> free k u end"]

theorem parent_rejected (isa : Bool) :
    ((Standard.prepare (if isa then .isabelle else .hol) bad.val).toOption.map
      fun p => (linkFilesWith _ _ (adapter p).hooks bad.val).isOk) = some false := by
  cases isa <;> lem_rfl

run_elab do
  for name in [``Site.written, ``Site.realized, ``Reading.facts_eq, ``Reading.operand, ``Reading.no_selector,
      ``Reading.specification_iff, ``Reading.pinned, ``ready, ``withOrdinary, ``scheduled, ``at_inputs, ``hol4, ``isabelle,
      ``matched, ``parent_rejected] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Tests

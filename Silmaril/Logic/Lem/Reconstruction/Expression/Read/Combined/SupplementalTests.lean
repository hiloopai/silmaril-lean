module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.GuardedTargets
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Binding
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read
meta import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read
meta import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # Nominal recursion, typed pattern arms and claims under the active policy -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.SupplementalTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 64000

private def inputs := lem_files% [
  "client.lem" => "open import Shop
    val use : bool -> bool
    let use t = match t with true -> true | false -> false end
    assert yes : use true
    assert no : use false",
  "shop.lem" => "type tree = Tip of bool | Fork of tree
    let rec walk (t:tree) : bool = match t with Tip b -> b | Fork x -> walk x end"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def prep (isa : Bool) :=
  (Shallow.success (Standard.prepare (target isa) inputs.val) (by cases isa <;> lem_rfl)).val

open Recursion.Nominal.Mutual.Written (adapterFor rules)
private def want (k : Key) := k == ["Shop", "walk"]

private def source (isa : Bool) :=
  inputs.link _ _ (adapterFor (prep isa) want).hooks (by cases isa <;> lem_rfl)

private def inc (isa : Bool) :=
  Component.right (D := (prep isa).types) (a := rules (prep isa).groups (target isa) want) (b := (prep isa).rules) rfl

private def full (isa : Bool) :=
  let p := prep isa
  let inst := (Recursion.Nominal.Mutual.Whole.reader p want).atTypes p.types
  Guarded.readerWith p (inc isa) inst.install 24 (hooks := (adapterFor p want).hooks)

private theorem covers (isa : Bool) :
    ((full isa).files? (source isa).development.files rfl rfl).isSome := by cases isa <;> lem_rfl

-- A third file calls the installed recursion inside a nominal match.
private def extra := lem_files% ["more.lem" => "open import Shop Client
  val run : tree -> bool
  let run t = match t with Tip b -> use b | Fork x -> use (walk x) end
  assert yes : run (Fork (Tip true))
  assert no : run (Fork (Tip false))"]

private def calls (isa : Bool) : Option (Bool × List Bool) := do
  let .ok d := linkAfter (adapterFor (prep isa) want).hooks (source isa).development extra.val | none
  return (((full isa).files? d.files rfl rfl).isSome, d.claims.map Claim.run)

#guard [false, true].all fun isa => calls isa == some (true, [true, false, true, false])

-- Removing either the form reader or the recursion installer loses coverage.
private theorem missing (isa : Bool) :
    let p := prep isa
    let fs := (source isa).development.files
    let types := (Recursion.Nominal.Mutual.Whole.datatypeReader p want).atTypes p.types
    ((Recursion.Nominal.Mutual.Whole.reader p want).files? fs rfl).isNone ∧
      ((Guarded.readerWith p (inc isa) types.install 24).files? fs rfl rfl).isNone := by
  cases isa <;> constructor <;> lem_rfl

run_cmd do
  for n in [``Guarded.readerWith, ``Guarded.binding_exposes, ``Guarded.targets, ``covers, ``missing] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.SupplementalTests

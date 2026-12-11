module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Lean.Util.CollectAxioms

/-! # Checking original sites under additional declaration policies -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Tests
open Recursion.Nominal
open scoped Shallow
set_option maxRecDepth 65536

def reader {t} (p : Standard.Prepared t) (want : Elaboration.Key → Bool) :=
  let B := Bundle.nominal p want
  B.readerWith p (Bundle.nominalComponent p want)

theorem original (isa : Bool) :
    let p := Mutual.Example.prepared isa
    let b := (Mutual.Written.Example.checked isa).development
    ((reader p (fun _ => true)).readBuild? b rfl rfl).isSome := by
  cases isa <;> lem_rfl

def skipped (isa : Bool) := Mutual.Example.inputs.link _ _
  (Mutual.Written.adapterFor (Mutual.Example.prepared isa) (fun _ => false)).hooks (by cases isa <;> lem_rfl)

theorem residual_only (isa : Bool) :
    let p := Mutual.Example.prepared isa
    ((reader p (fun _ => false)).report (skipped isa).development rfl rfl).map JobResult.accepted =
      [true, false, true] := by
  cases isa <;> lem_rfl

-- The policy checks both written nominal equations together with
-- an ordinary list recursion in the importing client.
private def more := Mutual.Example.inputs.append (lem_files% [
  "scan.lem" => "open import Client
    val scan : list bool -> bool
    let rec scan xs = match xs with [] -> true | x :: ys -> scan ys end
    assert all : scan observations"])

private def both (isa : Bool) := more.link _ _
  (Mutual.Written.adapterFor (Mutual.Example.prepared isa) (fun _ => true)).hooks (by cases isa <;> lem_rfl)

theorem together (isa : Bool) :
    ((reader (Mutual.Example.prepared isa) (fun _ => true)).readBuild? (both isa).development rfl rfl).isSome := by
  cases isa <;> lem_rfl

open Library.Collections Indreln.Source.Comparison

private def raw := lem_files% ["numeric.lem" => "
    type tag = | Mark
    val first : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a
    let first xs = xs.[0]
    assert seen : true"]

private def basis := (Shallow.success (Standard.prepare .hol raw.val) (by lem_rfl)).val
private def arb : Ordered.Arbitrary := fun _ _ _ => []

noncomputable section
private def cfg := Setup.overOrdered basis arb (Library.Lists.Unfoldr.adapter .hol basis.groups (fun _ _ _ _ => [])) rfl

private theorem allocations : PreservesAllocations basis.rules cfg.rules :=
  (Supplement.ordered basis arb).trans (Supplement.unfoldr _)

private def batch := raw.link cfg.rules basis.types cfg.hooks (by lem_rfl)
private def forward := Bundle.component basis cfg.incl 64 cfg.hooks

theorem forward_only :
    ((forward.readerWith basis cfg.incl 64 cfg.hooks).report batch.development rfl rfl).map JobResult.accepted =
      [false, false, false, true] := by lem_rfl

theorem allocated :
    let B := forward.withAllocations basis allocations
    ((B.readerWith basis cfg.incl 64 cfg.hooks).readBuild? batch.development rfl rfl).isSome := by lem_rfl

end

namespace Mixed

private def rows := lem_files% ["fields.lem" => "
    type row = <| flag : bool; spare : bool |>
    class (C 'a) val ok : 'a -> bool end
    instance (C bool) let ok b = b end
    val either : forall 'a. C 'a => ('a * 'a) -> bool
    let either (x,y) = if ok x then true else ok y
    val only : bool -> bool
    let {hol} only x = x
    val keep : bool -> bool
    let keep b = b
    declare termination_argument keep = automatic
    declare hol target_rep field flag r = keep r.spare
    declare isabelle target_rep field flag r = keep r.spare
    let v = <| flag = true; spare = false |>
    assert seen : either (v.flag, v.spare)
    assert different : keep v.spare"]

private def link (isa : Bool) := rows.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

theorem normal (isa : Bool) : (readLinked? (link isa) 32).isSome := by cases isa <;> lem_rfl

private def plan (isa : Bool) := (link isa).prepared
private def level (_ : String) := 0
private def part (isa : Bool) := Bundle.mappedNominalComponent (plan isa) level (fun _ => true)
private def hook (isa : Bool) := (plan isa).adapter _ (part isa)
private def mixed (isa : Bool) := (rows.link _ _ (hook isa) (by cases isa <;> lem_rfl)).development

private def readerAt {t} (p : Standard.Prepared t) :=
  let inc := Bundle.mappedNominalComponent p level (fun _ => true)
  (Bundle.mappedNominal p level (fuel := 32)).readerWith p inc 32

theorem expanded (isa : Bool) : ((readerAt (plan isa)).readBuild? (mixed isa) rfl rfl).isSome := by
  cases isa <;> lem_rfl

theorem inactive (isa : Bool) : ((mixed isa).world.lookup ["Fields", "only"]).isNone = isa := by
  cases isa <;> lem_rfl

end Mixed

run_elab do
  for name in [``original, ``residual_only, ``together, ``forward_only, ``allocated, ``Bundle.mappedNominal,
      ``Mixed.normal, ``Mixed.expanded, ``Mixed.inactive] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Tests

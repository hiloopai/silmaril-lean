module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
import all Silmaril.Logic.Lem.Shallow.Standard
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

run_elab do
  for name in [``original, ``residual_only, ``forward_only, ``allocated, ``Bundle.mappedNominal] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Tests

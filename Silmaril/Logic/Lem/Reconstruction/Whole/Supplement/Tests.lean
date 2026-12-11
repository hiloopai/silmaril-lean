module

import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # The same nominal family with and without its written RHS evidence -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Tests
open Recursion.Nominal
open scoped Shallow
set_option maxRecDepth 65536

def reader {t} (p : Standard.Prepared t) (want : Elaboration.Key → Bool) :=
  let B := Bundle.nominal p want
  ((Reader.ordinary (some (Bundle.nominalRules p want))).atTypes p.types).union B.install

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

run_elab do
  for name in [``original, ``residual_only, ``Bundle.mappedNominal] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Tests

module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Lean.Util.CollectAxioms

/-! # Protected library headers in a single history with ordinary definitions -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.LibraryTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 65536

-- The comparison signatures are from rems-project/lem 3802cb04,
-- library/basic_classes.lem:55,316. See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "basic_classes.lem" => "
    val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
    val pairEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> ('a * 'b) -> ('a * 'b) -> bool",
  "num.lem" => "type tag = | Local
    type natural
    type int32",
  "machine_word.lem" => "type ty8
    type mword 'a
    val msb : forall 'a. mword 'a -> bool",
  "use.lem" => "open import Num Basic_classes Machine_word
    val test : forall 'a. list 'a -> bool
    let rec test xs = match xs with [] -> true | x :: ys -> test ys end
    assert seen : test [true]"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

noncomputable section

private def batch (isa : Bool) := Shallow.success
  (Standard.linkFiles (target isa) files.val (profile := Standard.mathematical (target isa)))
  (by cases isa <;> lem_rfl)

private def project (isa : Bool) :=
  Standard.Linked.mk (batch isa).val.1 ⟨files.val, files.property, (batch isa).val.2⟩

theorem original (isa : Bool) :
    Standard.linkSources (target isa) _ (profile := Standard.mathematical (target isa)) = .ok (project isa) :=
  Standard.linkSources_of_files files.property (batch isa).property

theorem covered (isa : Bool) : (readLinked? (project isa)).isSome := by cases isa <;> lem_rfl

private def p (isa : Bool) := (project isa).prepared
private def level (_ : String) := 0
private def inc (isa : Bool) := Bundle.mappedNominalComponent (p isa) level (fun _ => true)
private def hooks (isa : Bool) := (p isa).adapter _ (inc isa)
private def b (isa : Bool) := (files.link _ _ (hooks isa) (by cases isa <;> lem_rfl)).development

private def readerAt {t} (plan : Standard.Prepared t) :=
  let part := Bundle.mappedNominalComponent plan level (fun _ => true)
  (Bundle.mappedNominal plan level).readerWith plan part

theorem mixed (isa : Bool) : ((readerAt (p isa)).readBuild? (b isa) rfl rfl).isSome := by
  cases isa <;> lem_rfl

theorem noPair (isa : Bool) : ((b isa).world.lookup Library.Basic.Op.pairBy.key).isNone := by
  cases isa <;> lem_rfl

end

run_elab do
  for name in [``original, ``covered, ``mixed, ``noPair] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.LibraryTests

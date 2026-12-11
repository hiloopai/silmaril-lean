module

import all Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Lean.Util.CollectAxioms

/-! # Protected library headers in a single history with ordinary definitions -/

namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.LibraryTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 65536

-- Selected signatures and printers from rems-project/lem 3802cb04,
-- library/{basic_classes,machine_word,num_extra}.lem. See NOTICES/Lem/LICENSE.
private def files := lem_files% [
  "basic_classes.lem" => "
    val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
    val pairEqualBy : forall 'a 'b. ('a -> 'a -> bool) -> ('b -> 'b -> bool) -> ('a * 'b) -> ('a * 'b) -> bool",
  "num.lem" => "type tag = | Local
    type natural
    type int32",
  "num_extra.lem" => "open import Num
    val naturalOfString : string -> natural",
  "machine_word.lem" => "open import Num
    type ty8
    type mword 'a
    val msb : forall 'a. mword 'a -> bool
    val native_size : forall 'a. nat
    declare hol      target_rep function native_size = `dimindex` (`the_value` : `itself` 'a)
    declare isabelle target_rep function native_size = `len_of` (`TYPE(_)` : `itself` 'a)
    val ocaml_inject : forall 'a. nat * natural -> mword 'a
    declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`",
  "use.lem" => "open import Num Num_extra Basic_classes Machine_word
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

-- The two selections have the same number of jobs even though the
-- numerical converter has an implementation in only one of them.
theorem jobs (isa : Bool) :
    (project isa).development.files.jobs.length = 14 ∧ (b isa).files.jobs.length = 14 := by
  cases isa <;> constructor <;> lem_rfl

theorem reserved (isa : Bool) :
    [Library.Basic.Op.pairBy.key, Library.Word.Installation.Unavailable.key].all (b isa).world.vacant := by
  cases isa <;> lem_rfl

theorem converter (isa : Bool) : ((b isa).world.lookup ["Num_extra", "naturalOfString"]).isNone = isa := by
  cases isa <;> lem_rfl

end

run_elab do
  for name in [``original, ``covered, ``mixed, ``jobs, ``reserved, ``converter] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.LibraryTests

module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # Aligned declarations on both targets, with and without generated functions -/

namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Tests
open Reconstruction
open scoped Shallow

private def generated := lem_files% ["sample.lem" => "
indreln [P : bool -> bool -> bool -> bool witness type W; check chk;
  outputs : input -> output -> output -> list]
  seed : forall (x : bool). x ==> P x true false",
  "client.lem" => "import Sample
let rows = Sample.outputs true
let verified = Sample.chk (Sample.seed_witness true)
assert yes : Sample.P true true false
assert swapped : Sample.P true false true
assert disabled : Sample.P false true false"]

-- The tc declaration in tests/ident_backend/basic_defs.lem at 3802cb04 (NOTICES/Lem/LICENSE).
private def poly := lem_files% ["basic_defs.lem" => "indreln \n[tc : forall 'a. ('a -> 'a -> bool) -> 'a -> 'a -> bool]
base : forall x r . \nr x x ==> tc r x x
and
trans : forall x r y z . \ntc r x y && tc r y z ==> tc r x z"]

private theorem generated_ok (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t generated.val).toOption.isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem poly_ok (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t poly.val (some Standard.fullPredicates)).toOption.isSome := by
  rcases ht with rfl | rfl <;> lem_rfl

private def results (t : Surface.Target) (swap : Bool) :=
  let input := generated.val.map fun src =>
    (src.filename, if swap then src.source.replace "==> P x true false" "==> P x false true" else src.source)
  (Standard.linkSources t input).toOption.map fun x => x.development.claims.map Elaboration.Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  results t false == some [true, false, false] && results t true == some [false, true, false]

private def genFile := generated.val.head?.get (by lem_rfl)
private def polyFile := poly.val.head?.get (by lem_rfl)
private def gd := genFile.decls.head?.get (by lem_rfl)
private def td := polyFile.decls.head?.get (by lem_rfl)

private def Aligned {t ss} (b : Standard.Linked t ss) (name : String) (d : Surface.Decl) : Prop :=
  ∃ s span p, let actual : Surface.Decl := ⟨span, d.val⟩
    s.path = [name] ∧ Elaboration.Job.install s actual p ∈ b.development.files.jobs ∧
    ∃ (w : Elaboration.World) (job : Elaboration.CheckedInstallation w s actual p)
      (_ : Elaboration.Extension job.world b.development.world)
      (x : Whole.Installation contract job.extension s actual p), law x

private theorem aligned {t ss} (b : Standard.Linked t ss) {name d}
    (src : Elaboration.InSources b.source.inputs [name] d.val)
    (shape : (d.val matches .relations ..) = true) (on : Elaboration.active t d.val) : Aligned b name d := by
  cases d with
  | mk span node =>
    cases node <;> try contradiction
    apply source_ready b.prepared.ownsRelations b.development src on

private theorem imported (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    Aligned (generated.standard t (generated_ok t ht)) "Sample" gd := by
  apply aligned
  · exact ⟨genFile, List.mem_cons_self, "Sample", by lem_rfl, .head⟩
  · lem_rfl
  · rcases ht with rfl | rfl <;> lem_rfl

private theorem higherOrder (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    Aligned (poly.standardWith t (some Standard.fullPredicates) (poly_ok t ht)) "Basic_defs" td := by
  apply aligned
  · exact ⟨polyFile, List.mem_cons_self, "Basic_defs", by lem_rfl, .head⟩
  · lem_rfl
  · rcases ht with rfl | rfl <;> lem_rfl

private def columns : Surface.DeclNode → List (Nat × Option Nat)
  | .relations _ _ rs => (slots rs).map fun x => (x.1.val, x.2.map Fin.val)
  | _ => []

private theorem eight : columns td.val =
    [(0, none), (0, some 0), (0, some 1), (0, some 2),
     (1, none), (1, some 0), (1, some 1), (1, some 2)] := by lem_rfl

run_elab do
  for n in [``locate_bijective, ``Evidence.operand, ``Evidence.populated, ``Evidence.reduct,
      ``Evidence.accepts_iff, ``Evidence.unfolds, ``ready, ``covered_iff, ``imported, ``higherOrder, ``eight] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Tests

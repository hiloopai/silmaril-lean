module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Coverage.Thms
import Silmaril.Logic.Lem.Standard.Thms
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

-- Keep the imported client fixed while reversing only the two outputs.
private def swapped := lem_files% ["sample.lem" => "
indreln [P : bool -> bool -> bool -> bool witness type W; check chk;
  outputs : input -> output -> output -> list]
  seed : forall (x : bool). x ==> P x false true"]

private theorem discriminates (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    (generated.standard t (generated_ok t ht)).development.claims.map Elaboration.Claim.run =
        [true, false, false] ∧
      (Standard.linkFiles t (swapped.val ++ generated.val.tail)).toOption.map
        (fun b => b.2.claims.map Elaboration.Claim.run) = some [false, true, false] := by
  rcases ht with rfl | rfl <;> constructor <;> lem_rfl

private def Matched {t ss} (b : Standard.Linked t ss) : Prop :=
  ∃ x : Whole.BatchTree profile t b.source.inputs (eraseBuild b.development), x.Matches alignment

private theorem imported (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    Matched (generated.standard t (generated_ok t ht)) :=
  (reader (generated.standard t (generated_ok t ht)).prepared.ownsRelations).covers _ rfl
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem higherOrder (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) :
    Matched (poly.standardWith t (some Standard.fullPredicates) (poly_ok t ht)) :=
  (reader (poly.standardWith t (some Standard.fullPredicates) (poly_ok t ht)).prepared.ownsRelations).covers _ rfl
    (by rcases ht with rfl | rfl <;> lem_rfl)

private def td := (poly.val.head?.get (by lem_rfl)).decls.head?.get (by lem_rfl)

private def columns : Surface.DeclNode → List (Nat × Option Nat)
  | .relations _ _ rs => (slots rs).map fun x => (x.1.val, x.2.map Fin.val)
  | _ => []

private theorem eight : columns td.val =
    [(0, none), (0, some 0), (0, some 1), (0, some 2),
     (1, none), (1, some 0), (1, some 1), (1, some 2)] := by lem_rfl

run_elab do
  for n in [``locate_bijective, ``Evidence.operand, ``Evidence.populated, ``Evidence.reduct,
      ``Evidence.accepts_iff, ``Evidence.unfolds, ``ready, ``covered_iff, ``imported, ``higherOrder,
      ``discriminates, ``eight] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Tests

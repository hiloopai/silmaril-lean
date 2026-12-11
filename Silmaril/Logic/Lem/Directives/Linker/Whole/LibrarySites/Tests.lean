module

import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Read
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Original Machine_word headers on both selections -/

namespace Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Tests
open Core Elaboration Reconstruction Library CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 8192

private def files := lem_files% [
  "machine_word.lem" =>
"declare {isabelle;coq;hol;ocaml} rename module = Lem_machine_word
type mword 'a
declare isabelle target_rep type mword 'a = `Word.word` 'a
declare hol      target_rep type mword 'a = `words$word` 'a
type itself 'a
declare hol      target_rep type itself 'a = `itself` 'a
declare isabelle target_rep type itself 'a = `itself` 'a
type ty8
declare isabelle target_rep type ty8 = `8`
declare hol target_rep type ty8 = `8`",
  "use.lem" =>
"open import Machine_word
val keep : mword ty8 -> mword ty8
let keep w = w
declare termination_argument keep = automatic"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def linked (isa : Bool) := files.standard (target isa) (by cases isa <;> decide +kernel)
private def b (isa : Bool) := CrossTarget.Spine.standard (linked isa)
private def cuts (isa : Bool) := (sites (b isa).development.files).filter fun a => a.decl.val matches .directive ..
private def read (isa : Bool) (a : Site (b isa).world) :=
  reader _ (target isa) (b isa).target_eq (linked isa).prepared.machine a.rules a.types a.install

private theorem occurrences (isa : Bool) :
    (cuts isa).map (·.decl.span.start.line) = if isa then [1, 3, 7, 9, 4] else [1, 4, 6, 10, 4] := by
  cases isa <;> lem_rfl

private theorem accepted (isa : Bool) : (cuts isa).all fun a => (read isa a).isSome := by
  cases isa <;> decide +kernel

private theorem installed (isa : Bool) (a : Site (b isa).world) (ha : a ∈ cuts isa) :
    let P := Standard.wordProfile (linked isa).prepared.size
    ∃ x : Whole.Installation (contract P (target isa)) a.install.extension a.scope a.decl a.pub,
      law P (target isa) (table P) x :=
  ((read isa a).get (List.all_eq_true.mp (accepted isa) a ha)).down

-- Keep the issued transition and its preceding world. Change one
-- component of the original site, including the scope or publication.
private def rejects (isa : Bool) (a : Site (b isa).world) : Bool :=
  let check (s : Scope) (node : Surface.DeclNode) (pub : Publication) :=
    (header? (Standard.wordProfile (linked isa).prepared.size) (target isa) s
      {a.decl with val := node} pub a.install.extension).isNone
  let changed := fun node => check a.scope node a.pub
  match a.decl.val with
  | .directive (.typeRep t id ps ⟨l, .backend text args⟩) =>
    let rep := fun u token xs => Surface.DeclNode.directive (.typeRep u id ps ⟨l, .backend token xs⟩)
    let wrong := if text == "8" then "7" else if isa then "words$word" else "Word.word"
    changed (rep (target (!isa)) text args) && changed (rep t wrong args) &&
      changed (rep t text [⟨l, .var "b"⟩]) && check a.scope a.decl.val {} &&
      check {a.scope with path := ["Other"]} a.decl.val a.pub
  | .directive (.renameModule ts x) => changed (.directive (.renameModule ts {x with val := "Lem_word"}))
  | .directive (.termination ts x auto) =>
    changed (.directive (.termination ts ⟨{x.root with val := "absent"}, []⟩ auto)) &&
      check a.scope a.decl.val {values := ["keep"]}
  | _ => false

private theorem controls (isa : Bool) : (cuts isa).all (rejects isa) := by
  cases isa <;> decide +kernel

private theorem application (isa : Bool) :
    wordAt (table (Standard.wordProfile (linked isa).prepared.size)) (target isa)
      (if isa then "Word.word" else "words$word") 8 = some ⟨BitVec 8, 0⟩ :=
  wordAt_width (name := "ty8") (by cases isa <;> rfl) (by cases isa <;> decide +kernel)

run_elab do
  for n in [``spelling_iff, ``Spelling.interpretation, ``Carrier.agrees_iff, ``Carrier.Agrees.inst, ``Carrier.Agrees.after,
      ``wordAt_width, ``wordAt_transport, ``Header.empty, ``Header.unchanged, ``Header.bijective, ``carrier_at, ``certified,
      ``reader, ``occurrences, ``installed, ``controls, ``application] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Tests

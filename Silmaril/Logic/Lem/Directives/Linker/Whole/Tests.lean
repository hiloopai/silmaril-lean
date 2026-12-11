module

import Silmaril.Logic.Lem.Directives.Linker.Whole.Thms
import Silmaril.Logic.Lem.Directives.Linker.Hooks
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Exact selected headers and all original operands -/

namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Tests
open Core Elaboration Reconstruction
open scoped Shallow
set_option maxRecDepth 8192

private def rules (t : Surface.Target) :=
  (External.rules t).union ((Linker.rules t).union (Examples.combinators t) rfl) rfl

private def hooks (t : Surface.Target) : Hooks (some (rules t)) TypeModel.unit :=
  ((External.adapter t .unit).combine ((Linker.adapter t .unit).combine (Examples.quotations t .unit) rfl) rfl).hooks

private def config (t : Surface.Target) : Config t (rules t) .unit where
  hooks := hooks t
  selected := rfl
  formats := some (.left (a := External.rules t) (b := (Linker.rules t).union (Examples.combinators t) rfl) rfl)

private def files := lem_files% ["sample.lem" =>
"val first : bool -> bool -> bool
let first x y = x
declare hol target_rep function first x y = special \"SND (%e,%e)\" y x
declare isabelle target_rep function first x y = special \"snd (%e,%e)\" y x
val second : bool -> bool -> bool
let second x y = y
declare hol target_rep function second x y = y
declare isabelle target_rep function second x y = y
val id : forall 'a. 'a -> 'a
let id x = x
declare isabelle target_rep function id = `id`
declare hol target_rep function id = `I`
assert p : first true false
assert chosen : second false true
assert call : id true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def project (isa : Bool) := files.link (rules (target isa)) .unit (hooks (target isa))
  (by cases isa <;> decide +kernel)

private theorem covered_source (isa : Bool) :
    let t := target isa
    let b := (project isa).development
    ∃ x : Whole.BatchTree (profile t (source t)) t (project isa).inputs (eraseBuild b),
      x.Matches (alignment (handlers t) t) :=
  (builtin (config (target isa))).covers (project isa).development rfl rfl (by cases isa <;> decide +kernel)

-- A different formal has the same type. Keep the issued transition fixed
-- and try to use it for a different subject, target, RHS or publication.
open CrossTarget.Scheduled in
private def attempt (change : Surface.DeclNode → Surface.DeclNode) (drop := false) :=
  let b := (project false).development
  let check (a : Site b.world) :=
    let hr := a.through.rules_eq.symm.trans b.files.extension.rules_eq
    let hd := a.through.types_eq.symm.trans b.files.extension.types_eq
    let c := config .hol
    let d : Surface.Decl := {a.decl with val := change a.decl.val}
    let pub := if drop then {} else a.pub
    let offer := offer? c hr hd a.scope d pub a.install.extension
    (offer.bind (certify? (handlers .hol) (by rw [hr]; rfl)
      ((builtin c).expression a.before hr hd a.scope.visible))).isSome
  (sites b.files).all check

private theorem occurrences (isa : Bool) :
    (CrossTarget.Scheduled.sites (project isa).development.files).map
      (fun a => (a.decl.span.start.line, (Whole.operands a.decl.val).length)) =
      if isa then [(4, 2), (8, 1), (11, 1)] else [(3, 2), (7, 1), (12, 1)] := by
  cases isa <;> lem_rfl

private def renameSubject : Surface.DeclNode → Surface.DeclNode
  | .directive (.termRep t k id [x, y] (.replacement e)) =>
    .directive (.termRep t k ⟨⟨id.root.span, "first"⟩, []⟩ [x, y] (.replacement e))
  | d => d

private def switch : Surface.DeclNode → Surface.DeclNode
  | .directive (.termRep t k id [x, y] (.replacement e)) =>
    .directive (.termRep t k id [y, x] (.replacement e))
  | d => d

private def retarget : Surface.DeclNode → Surface.DeclNode
  | .directive (.termRep _ k id xs rhs) => .directive (.termRep .isabelle k id xs rhs)
  | d => d

private def otherToken : Surface.DeclNode → Surface.DeclNode
  | .directive (.termRep t k id [] (.replacement e)) =>
    .directive (.termRep t k id [] (.replacement ⟨e.span, .backend "id"⟩))
  | d => d

private theorem controls :
    attempt id ∧ ¬attempt renameSubject ∧ ¬attempt switch ∧ ¬attempt retarget ∧ ¬attempt otherToken ∧ ¬attempt id true := by
  decide +kernel

private theorem observed (isa : Bool) :
    (project isa).development.claims.map (·.run) = [true, true, true] := by cases isa <;> lem_rfl

private def mixed := lem_files% [
  "use.lem" => "open import Simple
    assert seen : first true false
    assert rejected : first false true",
  "simple.lem" => "type t = | Item
    val first : forall 'a 'b. 'a -> 'b -> 'a
    let inline first x y = x
    declare hol target_rep function first = `K`"]

private def linked (isa : Bool) := mixed.standard (target isa) (by cases isa <;> decide +kernel)

private def configured {t} (p : Standard.Prepared t) : Config t p.rules p.types where
  selected := rfl
  classes := some p.classes
  hooks := p.hooks

private theorem composed (isa : Bool) :
    let d := linked isa
    let A := (alignment (handlers (target isa)) (target isa)).union (Whole.Datatypes.law d.prepared.groups)
    ∃ x : Whole.BatchTree _ d.prepared.rules.target d.source.inputs (eraseBuild d.development), x.Matches A :=
  ((builtin (configured (linked isa).prepared)).union
    ((Whole.Datatypes.reader (linked isa).prepared).atTypes _).install).covers
      (linked isa).development rfl rfl (by cases isa <;> decide +kernel)

example (isa : Bool) :
    (linked isa).development.claims.map (·.run) = [true, false] := by cases isa <;> lem_rfl

run_elab do
  for n in [``certificate, ``covered, ``reader, ``builtin, ``Quote.eval, ``realizes, ``eval_after, ``runtime,
      ``goal_realized, ``bijective, ``template_value, ``replacement_value, ``holeValues_eq, ``special_use,
      ``composed, ``occurrences, ``covered_source, ``controls, ``observed] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Directives.Linker.Whole.Tests

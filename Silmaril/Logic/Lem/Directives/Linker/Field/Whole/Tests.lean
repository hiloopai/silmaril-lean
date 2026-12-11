module

import all Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import all Silmaril.Logic.Lem.Reconstruction.Whole.Datatypes
import all Silmaril.Logic.Lem.Reconstruction.Whole.Union
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
meta import Lean.Util.CollectAxioms

/-! # Exact uncurried operands on original field jobs -/

namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests
open Core Elaboration CrossTarget.Scheduled
open scoped Shallow
set_option maxRecDepth 65536

private def parsed := lem_files% ["fields.lem" => "
type row = <| flag : bool; other : bool |>
let no = false
declare ascii_rep field flag = `alias`
declare hol target_rep field alias r = r.other
declare hol target_rep field other r = `F`
declare isabelle target_rep field alias r = r.other
declare isabelle target_rep field other r = `False`"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def project (isa : Bool) := parsed.standard (target isa) (by cases isa <;> lem_rfl)
private def rows (isa : Bool) := (sites (project isa).development.files).filter fun x =>
  x.decl.val matches .directive (.termRep _ .field ..) | .directive (.asciiRep _ .field ..)

-- An explicit assignment for this example, to the preceding Boolean definition.
private def literals : Assignment := fun w t text _ => do
  guard ((t == .hol && text == "F") || (t == .isabelle && text == "False"))
  let ⟨sig, c⟩ ← w.lookup ["Fields", "no"]
  return ⟨sig, c, fun _ => .bool⟩

-- A real preceding primitive, but it returns a list where a Boolean is required.
private def wrong : Assignment := fun w _ _ n =>
  some ((⟨_, Lists.Sym.nil, fun _ => .bool⟩ : Ref Lists.fragment n).map w.lists)

private def check? {t ss} (d : Standard.Linked t ss) (A : Assignment) (x : Site d.development.world) :=
  (reader d.prepared A).install (x.through.rules_eq.symm.trans d.development.files.extension.rules_eq) x.install

private theorem positions (isa : Bool) :
    (rows isa).map (fun x => (Reconstruction.Whole.operands x.decl.val).length) = [0, 1, 1] := by
  cases isa <;> lem_rfl

private theorem positive (isa : Bool) :
    (rows isa).all (fun x => (check? (project isa) literals x).isSome) := by
  cases isa <;> lem_rfl

private theorem missing (isa : Bool) :
    (rows isa).map (fun x => (check? (project isa) unassigned x).isSome) = [true, true, false] := by
  cases isa <;> lem_rfl

private theorem incompatible (isa : Bool) :
    (rows isa).map (fun x => (check? (project isa) wrong x).isSome) = [true, true, false] := by
  cases isa <;> lem_rfl

private theorem matched (isa : Bool) (x : Site (project isa).development.world) (hx : x ∈ rows isa) :
    ∃ y : Reconstruction.Whole.Installation (contract (project isa).prepared.groups (target isa) literals)
      x.install.extension x.scope x.decl x.pub, law _ _ _ y :=
  ((check? (project isa) literals x).get (List.all_eq_true.mp (positive isa) x hx)).down

private def third (isa : Bool) := (rows isa)[2]'(by
  have h := congrArg List.length (positions isa)
  rw [List.length_map] at h
  rw [h]; decide)

private def token (isa : Bool) := if isa then "False" else "F"
private def noRef (isa : Bool) :=
  (assign? literals (third isa).before (target isa) (token isa) (.bool : Ty 0)).get (by cases isa <;> lem_rfl)

private theorem runtime (isa : Bool) :
    let x := third isa
    let _ := x.before.types
    let c : Term x.before.frag Fin.elim0 (.bool : Ty 0) := (noRef isa).term
    c.eval x.before.runtime Fin.elim0 (fun i => i.elim0) = false := by
  cases isa <;> lem_rfl

private theorem quoted (isa : Bool) :
    ((Reconstruction.Whole.operands (third isa).decl.val).map (·.val)) = [.backend (token isa)] := by
  cases isa <;> lem_rfl

private theorem retained (isa : Bool) :
    let x := third isa
    literals (project isa).development.world (target isa) (token isa) 0 =
      some ((noRef isa).ref.map x.through.hom) := by
  cases isa <;> lem_rfl

private theorem batch (isa : Bool) :
    let d := project isa
    let P := (Reconstruction.Whole.Datatypes.profile d.prepared.groups).union
      (contract d.prepared.groups (target isa) literals)
    let A := (Reconstruction.Whole.Datatypes.alignment d.prepared.groups).union
      (law d.prepared.groups (target isa) literals)
    ∃ x : Reconstruction.Whole.BatchTree P d.prepared.rules.target d.source.inputs
      (Reconstruction.eraseBuild d.development), x.Matches A :=
  ((Reconstruction.Whole.Datatypes.reader (project isa).prepared).union
    (reader (project isa).prepared literals).install).covers _ rfl (by cases isa <;> lem_rfl)

private def quoteJob : Job → Bool
  | .install _ ⟨_, .directive (.termRep _ .field _ _ (.replacement ⟨_, .backend _⟩))⟩ _ => true
  | _ => false

private theorem selected (isa : Bool) :
    (Reconstruction.eraseBuild (project isa).development).chain.jobs.any quoteJob := by
  cases isa <;> lem_rfl

-- Neither the datatype contract nor an unassigned field contract
-- can authorize this quotation, regardless of the candidate trees.
open Reconstruction.Whole in
private theorem rejected (isa : Bool) :
    let d := project isa
    ¬ BatchTyped ((Datatypes.profile d.prepared.groups).union
      (contract d.prepared.groups (target isa) unassigned)) d.prepared.rules.target d.source.inputs
      (Reconstruction.eraseBuild d.development) := by
  intro d h
  obtain ⟨j, mem, hit⟩ := List.any_eq_true.mp (selected isa)
  unfold quoteJob at hit
  split at hit
  · obtain ⟨_, _, f, plan, (types | fields), typed⟩ := h.installation mem
    · obtain ⟨_, bad, _⟩ := types; cases bad
    · exact unassigned_rejected f ⟨plan, fields, typed⟩
  · cases hit

public def oracleInputs : List (String × String) := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed

run_elab do
  for name in [``batch, ``selected, ``rejected, ``retained, ``install_identity, ``assignment_install,
      ``positions, ``quoted, ``runtime, ``positive, ``missing, ``incompatible, ``matched, ``ready, ``covered_iff_supplied,
      ``frame_eq, ``unassigned_rejected, ``assign_iff, ``Assigned.unique, ``Assigned.type_unique,
      ``Origin.validates, ``Assigned.emits, ``Assigned.map_eq, ``Assigned.runtime, ``Assigned.eval,
      ``Quoted.realizes, ``Formals.lowers, ``Formals.locals_eq, ``Formals.arity_eq, ``Formals.eval_close, ``body_eval] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests

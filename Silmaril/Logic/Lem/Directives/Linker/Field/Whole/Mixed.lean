module

import all Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Union
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import all Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
import all Silmaril.Logic.Lem.Datatype.Source.Whole.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Lean.Util.CollectAxioms

/-! # One spelling and backend token on two different kinds of declaration -/

namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed
open Core Elaboration
open Reconstruction.Expression.Read.Combined
open Reconstruction.Whole (BatchTree)
open scoped Shallow
set_option maxRecDepth 65536

private def parsed := lem_files% [
"names.lem" => "type row = <| echo : bool -> bool |>
val echo : forall 'a. 'a -> 'a
let echo x = x
declare ascii_rep field echo = `choose`
declare ascii_rep function echo = `choose`
declare hol target_rep function choose = `I`
declare isabelle target_rep function choose = `id`
declare hol target_rep field choose r = `I`
declare isabelle target_rep field choose r = `id`",
"use.lem" => "open import Names
assert ordinary : choose true
assert projected : (<| choose = fun x -> false |>).choose true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private def config {t} (p : Standard.Prepared t) : Linker.Whole.Config t p.rules p.types where
  selected := rfl
  hooks := p.hooks
  classes := some p.classes

private def assignIdentity : Assignment := fun w t text _ => do
  guard (Examples.isIdentity t text)
  let ⟨sig, c⟩ ← w.lookup ["Names", "echo"]
  return ⟨sig, c, fun _ => .bool⟩

private def mixed {t} (p : Standard.Prepared t) (A : Assignment) :=
  let ordinary := Guarded.alignment p (Linker.Whole.law (Linker.Whole.handlers t) t)
  (ordinary.union (Reconstruction.Whole.Datatypes.law p.groups)).union (law p.groups t A)

private def combined {t} (p : Standard.Prepared t) (A : Assignment) :
    Reconstruction.Whole.ReaderAt (mixed p A) (some p.rules) p.types :=
  let g := Linker.Whole.builtin (config p)
  let data := (Datatype.Source.Whole.reader p).atTypes p.types
  let fld := (reader p A).atTypes p.types
  ((Guarded.reader p g.install).union data.install).union fld.install

private def linked (isa : Bool) := parsed.standard (target isa) (by cases isa <;> lem_rfl)

private theorem matched (isa : Bool) :
    let d := linked isa
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (Reconstruction.eraseBuild d.development),
      x.Matches (mixed d.prepared assignIdentity) :=
  (combined (linked isa).prepared assignIdentity).covers _ rfl rfl (by cases isa <;> lem_rfl)

private theorem absent (isa : Bool) :
    let d := linked isa
    ((combined d.prepared unassigned).files? d.development.files rfl rfl).isSome = false := by
  cases isa <;> lem_rfl

private def fieldLiteral : Job → Bool
  | .install _ ⟨_, .directive (.termRep _ .field _ _ (.replacement ⟨_, .backend _⟩))⟩ _ => true
  | _ => false

-- The general directive and datatype alternatives rule out the site
-- for every plan. Missing the assignment therefore precludes any tree.
private theorem selected (isa) :
    (Reconstruction.eraseBuild (linked isa).development).chain.jobs.any fieldLiteral := by
  cases isa <;> lem_rfl

open Reconstruction.Whole in
private theorem impossible (isa : Bool) :
    let d := linked isa
    let P := Guarded.profile d.prepared (Linker.Whole.contract (target isa) (Linker.Whole.source (target isa)))
    ¬ BatchTyped ((P.union (Datatypes.contract d.prepared.groups)).union
      (contract d.prepared.groups (target isa) unassigned)) d.prepared.rules.target d.source.inputs
      (Reconstruction.eraseBuild d.development) := by
  intro d P h
  obtain ⟨job, mem, hit⟩ := List.any_eq_true.mp (selected isa)
  unfold fieldLiteral at hit
  split at hit
  · obtain ⟨_, _, f, plan, ((ordinary | types) | fields), typed⟩ := h.installation mem
    · exact Union.disjoint .term ordinary
    · obtain ⟨_, bad, _⟩ := types; cases bad
    · exact unassigned_rejected f ⟨plan, fields, typed⟩
  · cases hit

private def site (isa) :=
  ((CrossTarget.Scheduled.sites (linked isa).development.files).find? (fieldLiteral ·.job)).get (by cases isa <;> lem_rfl)

private def token (isa : Bool) := if isa then "id" else "I"

private def assigned (isa) :=
  (assign? assignIdentity (site isa).before (target isa) (token isa) (.arr .bool .bool : Ty 0)).get
    (by cases isa <;> lem_rfl)

private theorem siteToken (isa) :
    ((Reconstruction.Whole.operands (site isa).decl.val).map (·.val)) = [.backend (token isa)] := by
  cases isa <;> lem_rfl

private theorem identity (isa) (x : Bool) :
    let w := (site isa).before
    letI := w.types
    (assigned isa).term.value w.runtime Fin.elim0 x = x := by cases isa <;> lem_rfl

-- Read the second claim with the allocated constructor and projection
-- in the final runtime. The ordinary assertion uses the identity function.
private abbrev W (isa) := (linked isa).development.world

private def G (isa) := (linked isa).prepared.groups
private def ns (isa) := publicNames (linked isa).development.exports
private def path : Surface.Path := ⟨⟨default, "Names"⟩, [⟨default, "choose"⟩]⟩
private def f (isa) := ((G isa).fieldSignature? (ns isa) path).get (by cases isa <;> lem_rfl)
private def R (isa) : Datatype.Adapter.Focus (W isa).types 0 :=
  have eq : (G isa).types = (W isa).types := (linked isa).development.files.extension.types_eq.symm
  eq ▸ ((f isa).record (fun _ => Ty.bool)).branch
private def inc (isa) :=
  let d := linked isa
  let a := Datatype.Source.Expression.standardRuntime d.prepared (.refl _) d.development.world
    d.development.files.extension.rules_eq d.development.files.extension.types_eq
  a.use (R isa)
private theorem count (isa) : ((R isa).group.layout (R isa).index (R isa).tag).arity = 1 := by
  cases isa <;> lem_rfl
private def j (isa) : (R isa).Slot := ⟨0, by rw [count]; decide⟩
private theorem first (isa) : (R isa).arg (j isa) = .arr .bool .bool := by cases isa <;> lem_rfl
private theorem ty (isa) (i : (R isa).Slot) : (R isa).arg i = .arr .bool .bool := by
  have h : i = j isa := by apply Fin.ext; have := count isa; have := i.isLt; have := (j isa).isLt; omega
  rw [h, first]

private def arg (isa) (i : (R isa).Slot) : Term (W isa).frag Fin.elim0 ((R isa).arg i) :=
  (ty isa i).symm ▸ .lam (.bool false)
private def expected (isa) : Term (W isa).frag Fin.elim0 (.bool : Ty 0) :=
  let body := (R isa).get (inc isa) (((R isa).intro (inc isa)).apps (arg isa)) (j isa)
  .app (ty isa (j isa) ▸ body) (.bool true)

private def claim (isa) := ((linked isa).development.claims[1]?).get (by cases isa <;> lem_rfl)

private theorem same_term (isa) : (claim isa).term = expected isa :=
  ((Reconstruction.Expression.Read.same? (W isa) (claim isa).term (expected isa)).get (by cases isa <;> lem_rfl)).down

private theorem at_true {w : World} {a : Ty 0} (h : a = .arr .bool .bool)
    (u : Term w.frag Fin.elim0 a)
    (eq : letI := w.types
      u.value w.runtime Fin.elim0 = (h.symm ▸ (.lam (.bool false)) : Term w.frag Fin.elim0 a).value w.runtime Fin.elim0) :
    letI := w.types
    (Term.app (h ▸ u : Term w.frag Fin.elim0 (.arr .bool .bool : Ty 0)) (.bool true)).value
      w.runtime Fin.elim0 = false := by
  cases h
  exact congrFun eq true

private theorem projected (isa) : (claim isa).run = false := by
  rw [Claim.run, same_term]
  let _ := (W isa).types
  unfold expected
  apply at_true
  unfold Term.value
  rw [Datatype.Adapter.Focus.selection, Term.eval_apps, Datatype.Adapter.Focus.introduction,
    Datatype.Adapter.Focus.project_build]
  rfl

private theorem observed (isa : Bool) : (linked isa).development.claims.map (·.run) = [true, false] := by
  rw [← projected isa]
  cases isa <;> lem_rfl

public def oracleInputs : List (String × String) := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed

run_elab do
  for name in [``Union.disjoint, ``Union.matches_iff, ``Union.covered_iff, ``Union.covered_iff_supplied,
      ``Union.general_declines, ``matched, ``absent, ``impossible, ``siteToken, ``identity, ``observed] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed

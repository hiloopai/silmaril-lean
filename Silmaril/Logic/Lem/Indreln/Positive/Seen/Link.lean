module

public import Silmaril.Logic.Lem.Indreln.Positive.Seen.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Whole
import Silmaril.Logic.Lem.Indreln.Source.Positive.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # The installed predicate of the complete limit file -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Seen.Link
open Core Reconstruction.Expression Elaboration
open scoped Shallow
open Read.Combined

set_option maxRecDepth 48000
set_option Elab.async false

variable (isa : Bool)
attribute [local irreducible] linked

/-- Use the standard meanings from the checked prefix, before the relation exists. -/
@[expose] noncomputable def dialect : Source.Positive.Dialect (plan isa).types where
  forms _ n ps := Guarded.Form (plan isa) (world isa) n ps
  value _ h n ps δ := Read.Mixed.onTypes ((site isa).types_eq.trans h.symm)
    (Guarded.meaning (plan isa) (world isa) n ps δ)

private noncomputable abbrev extra := Source.Positive.policy (dialect isa) (target isa)

/-- Extend only the declaration rule. The basis and the class notes stay unchanged. -/
@[expose] noncomputable def rules : Rules :=
  let p := (plan isa).rules
  {p with declaration := ((Source.Positive.policy (dialect isa) (target isa)).union p rfl).declaration}

private noncomputable def standardPart : Component (plan isa).rules (rules isa) (plan isa).types :=
  letI := (plan isa).types
  ⟨⟨rfl, by intros; assumption, by intros; right; assumption, by intros; assumption⟩,
    by intros; assumption, .id, ⟨Hom.id _, rfl⟩⟩

private theorem positivePart : (extra isa).Included (rules isa) :=
  ⟨rfl, fun _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ h => Or.inl h, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩

private noncomputable def replay :=
  imports.link (rules isa) (plan isa).types ((plan isa).adapter _ (standardPart isa)) (by cases isa <;> lem_rfl)
private noncomputable abbrev pre := (replay isa).development
private noncomputable abbrev w := (pre isa).world
attribute [local irreducible] replay
private theorem frame : (w isa).frame = (world isa).frame := by cases isa <;> lem_rfl

-- View the replay at the original lookup and carrier indices.
private def indexed (u v : World) (h : u.rules.isSome) (eq : v.frame = u.frame) : World :=
  {u with
    rules := v.rules, notes := v.notes
    dataLaw := fun _ => u.dataLaw h
    listsLaw := fun _ => u.listsLaw h
    basis := fun r hr => cast (congrArg (fun f : Frame =>
      @Pattern.Includes f.types _ _ f.runtime (r.basis f.types).reference) eq) (v.basis r hr)}

private noncomputable def before :=
  indexed (world isa) (w isa) (congrArg Option.isSome (site isa).rules_eq) (frame isa)

private theorem replay_eq : w isa = before isa := by cases isa <;> lem_rfl

private noncomputable abbrev pub := Source.Adapter.publication (scope isa) members rows

-- The same trees can now be used without any changes of symbols or local indices.
private def reindex {a b : World} {n : Namespace} (h : a.rules.isSome) (e : b.frame = a.frame)
    {ps ms rs σ ann tags code} (g : Source.Positive.Group a n ps ms rs σ ann tags code) :
    Source.Positive.Group (indexed a b h e) n ps ms rs σ ann tags code where
  nonempty := g.nonempty
  members := g.members
  labels := g.labels
  rule k :=
    let u := g.rule k
    ⟨u.locals, u.distinct, u.annotations, u.member, u.target, u.arity, u.premise, u.args⟩
  covers := g.covers

private abbrev member := members.get (0 : Fin 1)
private noncomputable def getHeader :=
  Source.Positive.checkAnnotation? (ns isa) [] 32 member.scheme.body (predicateTypes sig 0)
private theorem header : Source.Header (Source.Adapter.environment (scope isa)) [] member (sig 0) :=
  ⟨rfl, ((getHeader isa).get (by cases isa <;> lem_rfl)).down⟩

private noncomputable def batch :
    Source.Positive.Batch (dialect isa) (target isa) (before isa) (scope isa) decl (pub isa) where
  types := (site isa).types_eq
  targets := .all
  ms := members
  rs := rows
  original := rfl
  selected := by cases isa <;> lem_rfl
  plain := rfl
  published := rfl
  ps := []
  rigid := by decide
  sig := sig
  headers i := by change Fin 1 at i; rw [Fin.eq_zero i]; exact header isa
  fits i := by change Fin 1 at i; rw [Fin.eq_zero i]; cases isa <;> decide +kernel
  fresh i := by change Fin 1 at i; rw [Fin.eq_zero i]; constructor <;> cases isa <;> lem_rfl
  code := emit isa
  ok := ok isa
  group := reindex (congrArg Option.isSome (site isa).rules_eq) (frame isa) (group isa)
  meets := by
    refine Eq.mp ?_ (agrees isa Fin.elim0).2.2.2
    lem_rfl
  realizes δ := (agrees isa δ).2.2.1
  mono δ := by
    refine Eq.mp ?_ (monotone isa δ)
    lem_rfl

private noncomputable def issued := (batch isa).install (positivePart isa) (pre isa).files.extension.rules_eq
private noncomputable abbrev job := Job.install (scope isa) decl (pub isa)

private noncomputable def layoutResult :=
  let init := fileScope (pre isa).exports (before isa) file "Limit"
  (Shallow.success (layoutWith Source.Positive.plan (target isa) default 64 init file.decls)
    (by cases isa <;> lem_rfl)).val

private noncomputable def root :
    TypedFile (target isa) (pre isa).exports (before isa) file (issued isa).world where
  name := "Limit"
  named := by lem_rfl
  fresh := by cases isa <;> lem_rfl
  ready := by cases isa <;> decide +kernel
  finalScope := (layoutResult isa).val.1
  jobs := [job isa]
  layout := by
    have eq : (layoutResult isa).val.2 = [job isa] := by cases isa <;> lem_rfl
    exact eq ▸ (layoutResult isa).property
  code := .install (issued isa).checked (by cases isa <;> lem_rfl) (.done _)
  namesChecked h := (h (by cases isa <;> lem_rfl)).elim

/-- A typed derivation for the whole root after its two checked imports. -/
noncomputable def chain : DevelopmentWith (rules isa) (plan isa).types (imports.val ++ original.val) :=
  let tail : Build (target isa) (pre isa).exports (before isa) original.val :=
    ⟨[file], .refl _, (root isa).register, (issued isa).world, .cons (root isa) (.nil ..)⟩
  let result := (pre isa).append
    (cast (congrArg (fun v => Build (target isa) (pre isa).exports v original.val) (replay_eq isa).symm) tail)
  have inputs : (replay isa).inputs = imports.val := by cases isa <;> lem_rfl
  inputs ▸ result

/-- The actual installation selected from the completed chain. -/
noncomputable def last :=
  ((CrossTarget.Scheduled.sites (chain isa).files).attach.getLast?).get (by cases isa <;> lem_rfl)

theorem job_eq : (last isa).val.job = Job.install (scope isa) decl
    (Source.Adapter.publication (scope isa) members rows) := by cases isa <;> lem_rfl

/-- Use `last.property` and this certificate with `Source.Positive.site_admitted`. -/
theorem whole :
    let z := (last isa).val
    ∃ x : Reconstruction.Whole.Installation _ z.install.extension z.scope z.decl z.pub,
      (Source.Positive.alignment (dialect isa) (target isa)).install x := by
  refine Eq.mp ?_ ((batch isa).issued (positivePart isa) (pre isa).files.extension.rules_eq)
  cases isa <;> lem_rfl

noncomputable def exported :=
  (Shallow.value? (chain isa) ["Limit", "seen"] ⟨0, .arr .bool (.arr .nat .bool)⟩).get
    (by cases isa <;> lem_rfl)

theorem key : (exported isa).key = ["Limit", "seen"] := by cases isa <;> lem_rfl

theorem exported_eq (δ : TyEnv 0) : (exported isa).apply δ = compiled isa δ :=
  by cases isa <;> lem_rfl

theorem exported_iff (δ : TyEnv 0) (b : Bool) (n : Nat) :
    (exported isa).apply δ b n = true ↔ b = false ∨ n = 0 := by
  rw [exported_eq]
  exact compiled_iff isa δ b n

end Silmaril.Logic.Lem.Indreln.Positive.Seen.Link

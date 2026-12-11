module

public import Silmaril.Logic.Lem.Directives.Linker.External.Thms
public import Silmaril.Logic.Lem.Directives.Inactive.Check
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Check all special function formats and sorts in a linked source

This audit can run after Standard or a composed policy. It returns
the actual typed holes even for a backend the development did not select.
-/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.External.Sites
open Elaboration CrossTarget
variable {t : Surface.Target} {ss : Sources} (b : Spine t ss)

abbrev Row := Key × Surface.Decl

@[expose] def destination : Surface.DeclNode → Option Surface.Target
  | .directive (.termRep dst .function _ _ (.special ..)) | .directive (.sorts dst ..) => some dst
  | _ => none

@[expose] def requested := (declarations b.source.inputs).filter fun x => (destination x.2.val).isSome

/-- For a selected site take the exact scheduled cut. For an excluded
site use the existing walk to the original sibling, before any later job. -/
structure Cut (x : Row) (dst : Surface.Target) where
  scope : Scope
  world : World
  policy : world.rules = some b.policy
  types : world.types = b.types
  atSite :
    ((t == dst) ∧ ∃ a ∈ Scheduled.sites b.development.files,
      (a.scope.path, a.decl) = x ∧ a.scope = scope ∧ a.before = world) ∨
    ((t == dst) = false ∧ ∃ a : Inactive.Site b x.1 x.2.span, a.scope = scope ∧ a.world = world)

def locate (x : Row) (dst : Surface.Target) (fuel : Nat) : Check (Cut b x dst) := do
  if on : t == dst then
    let some ⟨a, ha⟩ := (Scheduled.sites b.development.files).attach.find?
      (fun y => y.val.scope.path == x.1 && decide (y.val.decl.span = x.2.span))
      | reject x.2.span "missing selected backend declaration"
    if exactDecl : (a.scope.path, a.decl) = x then
      return ⟨a.scope, a.before, a.rules, a.types, .inl ⟨on, a, ha, exactDecl, rfl, rfl⟩⟩
    else reject x.2.span "different declaration at selected location"
  else
    let a ← Inactive.locate b x.1 x.2.span fuel
    return ⟨a.scope, a.world, a.rules, a.types, .inr ⟨Bool.eq_false_iff.mpr on, a, rfl, rfl⟩⟩

variable {b} {x : Row} {dst : Surface.Target} (c : Cut b x dst)

@[expose] def Cut.info := Private.visible b c.world c.policy c.scope.visible

/-- Class constraints belong to the subject's signature. They do not
bind extra source formals and cannot be silently dropped. -/
inductive Original (k : Key) (actual : Core.Scheme) : Classes.Qualified → Prop where
  | plain : c.info.context.methods.lookup k = none → c.info.context.qualified.lookup k = none →
      Original k actual ⟨actual, []⟩
  | qualified (q) : Classes.Adapter.Frozen c.info k actual q → Original k actual q

theorem Original.lower {k actual q} (h : Original c k actual q) : q.lower = actual := by
  cases h with
  | plain => rfl
  | qualified _ proof => cases proof <;> assumption

structure Subject (k : Key) (plain : Core.Scheme) where
  needs : List (Classes.Requirement plain.arity)
  symbol : c.world.frag.Const (Classes.Qualified.mk plain needs).lower
  found : c.world.lookup k = some ⟨_, symbol⟩
  profile : Original c k (Classes.Qualified.mk plain needs).lower ⟨plain, needs⟩

def resolve (key : Key) : Check (Σ sig, Subject c key sig) :=
  match h : c.world.lookup key with
  | none => reject x.2.span "no preceding symbol for backend format"
  | some ⟨sig, sym⟩ => do
    let ⟨q, proof⟩ : {q // Original c key sig q} ←
      match m : c.info.context.methods.lookup key, q : c.info.context.qualified.lookup key with
      | none, none => .ok ⟨_, .plain m q⟩
      | _, _ =>
        match Classes.Adapter.frozen c.info key sig with
        | some u => .ok ⟨u.val, .qualified u.val u.property⟩
        | none => reject x.2.span "backend format has inconsistent qualification"
    let eq := proof.lower c
    let symbol : c.world.frag.Const q.lower := eq.symm ▸ sym
    have found : c.world.lookup key = some ⟨_, symbol⟩ := by
      rw [h]; apply congrArg some; exact Sigma.ext eq.symm (eqRec_heq _ _).symm
    return ⟨q.plain, q.needs, symbol, found, eq.symm ▸ proof⟩

structure TermSite where
  source : Special dst c.scope x.2.val
  inputs : Inputs c.world.frame source
  checked : inputs.Checked
  subject : Subject c source.key inputs.scheme

def checkTerm (a : Special dst c.scope x.2.val) (fuel : Nat) : Check (TermSite c) := do
  let ⟨sig, subject⟩ ← resolve c a.key
  let go := fun ps => synthUsing c.world (b.hooks.runGroup c.world c.policy c.types) c.scope.visible ps fuel
  let p ← checkInputs go a sig
  return ⟨a, p.val, p.property.2, p.property.1.symm ▸ subject⟩

namespace TermSite

open Core
variable {c} (a : TermSite c)

abbrev profile := Classes.Qualified.mk a.inputs.scheme a.subject.needs

/-- A use of the actual canonical symbol with the declared dictionary
prefix, then the declared explicit formals, in their respective orders. -/
@[expose] def sourceAt (δ : TyEnv a.inputs.params.length) :=
  letI := c.world.types
  fun ds : Env δ (a.profile.domains Ty.param) =>
    Curried.uncurry δ a.inputs.domains a.inputs.result
      (Curried.uncurry δ (a.profile.domains Ty.param) a.inputs.scheme.body
        (c.world.runtime _ a.subject.symbol δ) ds)

/-- The choice of instance matters. A format that forgets a dictionary
can work for one instance and fail for another. -/
theorem sound (body : a.inputs.Recipe) {m} {Γ : Ctx a.inputs.params.length m}
    (f : Formats c.world.types) (args : Inline.Sub c.world.frag a.inputs.domains Γ)
    (δ : TyEnv a.inputs.params.length) (ds : @Env _ _ c.world.types δ (a.profile.domains Ty.param))
    (ρ : @Env _ _ c.world.types δ Γ) (backend : a.inputs.Interprets f δ body)
    (law : letI := c.world.types
      ∀ xs, (Inline.subst a.inputs.args body).eval c.world.runtime δ xs = a.sourceAt δ ds xs) :
    letI := c.world.types
    a.inputs.use f args δ ρ = some (a.sourceAt δ ds (fun i => (args i).eval c.world.runtime δ ρ)) := by
  let _ := c.world.types
  exact (a.inputs.eval_use body f args δ ρ backend).trans (congrArg some
    ((Inline.eval_subst c.world.runtime δ (Inline.subst a.inputs.args body) args ρ).trans (law _)))

end TermSite

structure Reading (b : Spine t ss) where
  row : Row
  target : Surface.Target
  intended : destination row.2.val = some target
  cut : Cut b row target
  typed : Sorts target cut.scope row.2.val ⊕ TermSite cut

@[expose] def Reading.identity (r : Reading b) : Surface.Target × Key :=
  (r.target, match r.typed with
    | .inl a => slot true a.key
    | .inr p => slot false p.source.key)

private def read (b : Spine t ss) (x : Row) (fuel : Nat) : Check {r : Reading b // r.row = x} := do
  match dst : destination x.2.val with
  | none => reject x.2.span "expected special format or sorts"
  | some u =>
    let c ← locate b x u fuel
    let some res := propose u c.scope x.2.span x.2.val | reject x.2.span "missing format or sorts"
    let ⟨proposal⟩ ← res.map ULift.up
    match proposal with
    | .inl a => return ⟨⟨x, u, dst, c, .inl a⟩, rfl⟩
    | .inr a =>
      let ⟨p⟩ ← (checkTerm c a fuel).map ULift.up
      return ⟨⟨x, u, dst, c, .inr p⟩, rfl⟩

private def collect (b : Spine t ss) (fuel : Nat) :
    (xs : List Row) → Check {rs : List (Reading b) // rs.map Reading.row = xs}
  | [] => .ok ⟨[], rfl⟩
  | x :: xs => do
    let r ← read b x fuel
    let rs ← collect b fuel xs
    return ⟨r.val :: rs.val, congrArg₂ List.cons r.property rs.property⟩

/-- Exact occurrence coverage, in source order, with each canonical
format/sorts slot used at most once per destination. -/
structure Batch (b : Spine t ss) where
  readings : List (Reading b)
  complete : readings.map Reading.row = requested b
  unique : (readings.map Reading.identity).Nodup

theorem Batch.covers (a : Batch b) (src : x ∈ declarations b.source.inputs)
    (wanted : (destination x.2.val).isSome) : ∃ r ∈ a.readings, r.row = x :=
  List.mem_map.mp (a.complete.symm ▸ (List.mem_filter.mpr ⟨src, wanted⟩ : x ∈ requested b))

def audit (b : Spine t ss) (fuel := 512) : Check (Batch b) := do
  let all ← collect b fuel (requested b)
  if h : (all.val.map Reading.identity).Nodup then return ⟨all.val, all.property, h⟩
  else reject default "repeated backend format or sorts for the same canonical key"

end Silmaril.Logic.Lem.Directives.Linker.External.Sites

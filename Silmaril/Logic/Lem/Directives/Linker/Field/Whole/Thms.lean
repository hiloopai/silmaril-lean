module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Values
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Field.Whole.Typing
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Field.Whole.Assignment

/-! # Coverage, exact operand trees and their interpretation under further links -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole
open Core Elaboration Reconstruction
open Reconstruction.Whole (Covered covered_iff)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w v : World} {s : Scope}
    {d : Surface.Decl} {p : Publication} {A : Assignment} {text : String} {n : Nat} {a : Ty n}

section Installation
variable {r : Rules} (inc : Component (rules P t) r P.types) (data : Component (P.rules t) r P.types)
    (hr : w.rules = some r) (hd : w.types = P.types)
    (go : (ps : List String) → RecurKeys w s.visible ps) {i : CheckedInstallation w s d p}

/-- The field hook returns the same world and the identity on all its
symbols. Lexical effects are applied separately by scope publication. -/
theorem install_identity (ok : install inc data hr hd p go d = some (.ok i)) :
    (⟨i.world, i.extension⟩ : Σ v, Extension w v) = ⟨w, .id w⟩ :=
  Proofs.identity inc data hr hd go ok

/-- Any assignment agrees across this field installation, including
missing entries and backend names on other targets. -/
theorem assignment_install (ok : install inc data hr hd p go d = some (.ok i))
    (table : Assignment) (dst : Surface.Target) (text : String) (n : Nat) :
    table i.world dst text n = (table w dst text n).map (Ref.map i.extension.hom) :=
  Proofs.assignment inc data hr hd go ok table dst text n

end Installation

/-- Missing assignments and assignments at the wrong type both fail. -/
theorem assign_iff : (assign? A w t text a).isSome ↔ Nonempty (Assigned A w t text a) :=
  Proofs.available

theorem Assigned.unique (x y : Assigned A w t text a) : x = y := Proofs.unique x y

theorem Assigned.type_unique {b : Ty n} (x : Assigned A w t text a) (y : Assigned A w t text b) : a = b :=
  x.typed.symm.trans ((congrArg Ref.type (Option.some.inj (x.found.symm.trans y.found))).trans y.typed)

/-- These very terms justify the field step. A token assignment is
external and cannot inject an extra source premise or value. -/
theorem Origin.validates (c : Origin P t A w s d p) (frame : v.frame = w.frame) :
    Step P t w.frame s d.val p v.frame c.premises ∧
      ∀ child ∈ c.premises, DeclPremise.Lowered (w := w) child :=
  Proofs.validates c frame

variable {r q : Rules}

/-- Inclusion of a trusted component alone does not justify a union.
Both alternatives must respect the field check at this publication. -/
theorem OwnsAt.union_iff {u z : Frame} (eq : r.target = q.target) :
    OwnsAt P (r.union q eq) u s d p z ↔ OwnsAt P r u s d p z ∧ OwnsAt P q u s d p z :=
  Proofs.union_iff eq

theorem Owns.union (l : Owns P r) (h : Owns P q) (eq : r.target = q.target) : Owns P (r.union q eq) :=
  fun u s d p z form => (OwnsAt.union_iff eq).mpr ⟨l u s d p z form, h u s d p z form⟩

theorem Owns.standard (a : Standard.Prepared t) : Owns a.groups a.rules :=
  fun _ _ _ _ _ form => a.fieldPolicy form

/-- For each checked step, the matching trees recover its exact
premises, including the open Lem term. Elaboration need not be unique. -/
theorem matches_step {cs} (rule : Step P t w.frame s d.val p v.frame cs)
    (good : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) (sup : Supplied P t A w s d.val p) :
    ∃ c : Origin P t A w s d p, c.premises = cs ∧ ∃ xs : c.plan.Trees w s, c.Matches xs :=
  Proofs.matches_step rule good sup

/-- Match the exact, uncurried expression using only the rule inversion
at this transition. No premise is checked in a different world or scope. -/
theorem readyAt (f : Extension w v) (hr : w.rules = some r) (pol : OwnsAt P r w.frame s d p v.frame)
    (auth : Authorized w v s d p) (sup : Supplied P r.target A w s d.val p) :
    ∃ x : Reconstruction.Whole.Installation (contract P r.target A) f s d p, law _ _ _ x :=
  Proofs.readyAt f hr pol auth sup

theorem covered_iff_suppliedAt (f : Extension w v) (hr : w.rules = some r)
    (pol : OwnsAt P r w.frame s d p v.frame) (auth : Authorized w v s d p) :
    Covered (contract P r.target A) f s d p ↔ Supplied P r.target A w s d.val p := by
  constructor
  · rintro ⟨_, ⟨_, _, c, _⟩, _⟩; exact Proofs.supplied c
  · intro h; obtain ⟨x, _⟩ := readyAt f hr pol auth h; exact (covered_iff f).mpr ⟨x⟩

theorem ready (a : Standard.Prepared t) (f : Extension w v) (hr : w.rules = some a.rules)
    (form : IsDirective d.val) (auth : Authorized w v s d p) (sup : Supplied a.groups t A w s d.val p) :
    ∃ x : Reconstruction.Whole.Installation (contract a.groups t A) f s d p, law _ _ _ x :=
  readyAt f hr (Owns.standard a _ _ _ _ _ form) auth sup

theorem covered_iff_supplied (a : Standard.Prepared t) (f : Extension w v) (hr : w.rules = some a.rules)
    (form : IsDirective d.val) (auth : Authorized w v s d p) :
    Covered (contract a.groups t A) f s d p ↔ Supplied a.groups t A w s d.val p :=
  covered_iff_suppliedAt f hr (Owns.standard a _ _ _ _ _ form) auth

theorem frame_eq {f : Extension w v} (h : Covered (contract P t A) f s d p) : v.frame = w.frame :=
  let ⟨_, ok, _⟩ := h
  ok.2.1

theorem unassigned_rejected {l dst path xs loc} (f : Extension w v) :
    ¬ Covered (contract P t unassigned) f s
      ⟨l, .directive (.termRep dst .field path xs (.replacement ⟨loc, .backend text⟩))⟩ p := by
  rintro ⟨_, ⟨_, _, c, _⟩, _⟩
  obtain ⟨_, _, ⟨b⟩⟩ := Proofs.supplied c
  cases b.found

variable {ps : List String} {D : TypeModel}

theorem Quoted.realizes (M : @Model D w.frag) (δ : TyEnv ps.length) :
    letI := D
    Expression.Realizes (X := Quoted A w t ps) M δ Quoted.code (fun _ _ => True) (Quoted.meaning M δ) :=
  Proofs.realizes M δ

theorem Assigned.emits {ls ns Γ} {a : Ty ps.length} (b : Assigned A w t text a) :
    (b.tree (ns := ns) (ls := ls) (Γ := Γ)).emit Quoted.code = b.term := rfl

/-- Agreement at the requested entry suffices. Other entries can
change, and no later name resolution is used. -/
theorem Assigned.map_eq {m} {Γ : Ctx n m} (x : Assigned A w t text a) (y : Assigned A v t text a)
    (f : Extension w v) (same : A v t text n = some (x.ref.map f.hom)) :
    (y.term : Term v.frag Γ a) = x.term.map f.hom := by
  rw [y.unique (x.map f same)]
  obtain ⟨r, _, eq⟩ := x
  cases eq; rfl

/-- Even in a later model, a quoted operand denotes precisely its
assigned symbol and instance. No assumptions on lists or products. -/
theorem Assigned.eval {m} {Γ : Ctx n m} (b : Assigned A w t text a)
    (f : Extension w v) (M : @Model D v.frag) (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) :
    letI := D
    (b.term.map f.hom).eval M δ ρ = b.typed ▸ b.ref.eval (M.reduct f.hom) δ := by
  obtain ⟨r, _, eq⟩ := b
  cases eq
  rfl

/-- Every continuation preserves the assigned primitive in the
designated runtime, for all type and local environments. -/
theorem Assigned.runtime {m} {Γ : Ctx n m} (b : Assigned A w t text a)
    (f : Extension w v) (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (b.term.map f.hom).eval (v.runtimeAt f.types_eq) δ ρ = b.typed ▸ b.ref.eval w.runtime δ := by
  let _ := w.types
  rw [b.eval, f.runtime_reduct]

open Expression in
/-- Compare the curried candidate in a later model with the original
open term in its reduct, including the checked adapter children. -/
theorem body_eval {path xs rhs} (q : Subject P t s path xs (.replacement rhs))
    (b : q.args.input.Code w.frag)
    (e : Derivation w s.visible q.sig.params q.args.input.locals q.args.input.ctx rhs.val q.args.input.result)
    (exactBody : e.Valid ∧ e.emit Installed.code = b)
    (f : Extension w v) (M : @Model D v.frag) (δ : TyEnv q.sig.params.length)
    (data : letI := D; (M.reduct f.hom).reduct w.data = Data.model)
    (lists : letI := D; (M.reduct f.hom).reduct w.lists = Lists.model) :
    letI := D
    ((q.args.formals.close b).map f.hom).eval M δ =
      q.args.formals.value (e.denote (M.reduct f.hom) δ (Installed.interpret (M.reduct f.hom) δ)) := by
  let _ := D
  rw [← exactBody.2, funext (Term.eval_map f.hom M δ _), q.args.formals.eval_close]
  exact congrArg _ (e.eval_emit data lists (Installed.realizes _ _) exactBody.1)

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole

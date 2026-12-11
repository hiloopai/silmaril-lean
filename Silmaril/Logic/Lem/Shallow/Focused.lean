module

public import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Development.Source.Thms

/-! # Sharing named proofs across developments

Check only the selected native statements, in their declaration frames.
This retains the exact typed body with all its type and local binders.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration Core
variable {w : World}

def originHolds (q : Obligation w) : Prop :=
  q.body.sentence.holds ⟨q.origin.types, q.origin.runtime⟩

theorem holds_origin (q : Obligation w) :
    q.sentence.holds ⟨w.types, w.runtime⟩ = originHolds q :=
  propext (Development.obligation_origin q)

/-- Quantify over an environment one local at a time in index order.
Only closed indices into the inferred context are reduced. -/
def allArgs : {n : Nat} → (A : Fin n → Type) → (((i : Fin n) → A i) → Prop) → Prop
  | 0, _, p => p (fun i => i.elim0)
  | _ + 1, A, p => ∀ x : A 0, allArgs (fun i => A i.succ) (fun tail => p (consArg x tail))

theorem allArgs_iff {n} (A : Fin n → Type) (p : ((i : Fin n) → A i) → Prop) :
    allArgs A p ↔ ∀ xs, p xs := by
  induction n with
  | zero => exact ⟨fun h xs => (Subsingleton.elim (fun i => i.elim0) xs) ▸ h, fun h => h _⟩
  | succ n ih => simp only [allArgs, ih, consArg_eq_cases, Fin.forall_fin_succ_pi]; rfl

/-- Type parameters remain universal. Dictionary locals are ordinary arguments. -/
def curriedOrigin (q : Obligation w) : Prop :=
  let s := q.body.sentence
  letI := q.origin.types
  ∀ δ : TyEnv s.params, allArgs (fun i => Val δ (s.ctx i))
    fun ρ => s.body.eval q.origin.runtime δ ρ = true

theorem curriedOrigin_eq (q : Obligation w) : curriedOrigin q = originHolds q := by
  simp only [curriedOrigin, allArgs_iff]; rfl

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}
variable {b : Build t reg w fs} {key : Key}

/-- Line and binder counts help identify a site. Only the statement carries
semantic information. It includes the typed context and the selected body. -/
structure ClaimView where
  key : Key
  line : Nat
  arity : Nat
  depth : Nat
  statement : Prop

def ClaimView.of (q : Obligation w) : ClaimView :=
  ⟨q.key, q.source.span.start.line, q.body.sentence.params, q.body.sentence.depth, originHolds q⟩

def views (b : Build t reg w fs) (keep : Obligation b.world → Bool) :=
  (b.obligations.filter keep).map ClaimView.of

/-- A table of native statements for several named claims in one conversion. -/
def curriedViews (b : Build t reg w fs) (keep : Obligation b.world → Bool) :=
  (b.obligations.filter keep).map fun q => {ClaimView.of q with statement := curriedOrigin q}

theorem curriedViews_eq (b : Build t reg w fs) (keep : Obligation b.world → Bool) :
    curriedViews b keep = views b keep := by
  simp only [curriedViews, curriedOrigin_eq]; rfl

def ClaimView.lookup (xs : List ClaimView) (key : Key) :=
  (xs.find? fun x => x.key == key).map ClaimView.statement

/-- Keep *every* occurrence of the requested key, including earlier
occurrences. No global uniqueness assumption is needed. -/
theorem views_lookup (keep : Obligation b.world → Bool)
    (all : ∀ q, q.key = key → keep q = true) :
    proposition? b key = ClaimView.lookup (views b keep) key := by
  unfold proposition? Build.obligation? views ClaimView.lookup
  induction b.obligations with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.key = key
    · simp [all _ h, h, ClaimView.of, holds_origin]
    · cases k : keep x <;> simp [k, h, ClaimView.of, ih]

/-- Covers every selected job, including any duplicate names. -/
theorem views_hold {keep : Obligation b.world → Bool} (proved : ∀ x ∈ views b keep, x.statement)
    (q : Obligation b.world) (mem : q ∈ b.obligations) (incl : keep q) :
    q.sentence.holds ⟨b.world.types, b.world.runtime⟩ := by
  rw [holds_origin]
  exact proved (ClaimView.of q) (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, incl⟩))

/-- A single successful observation also proves the underlying check succeeded. -/
theorem accepted_of_view {α β : Type _} (r : Check α) (f : α → β) {x}
    (h : r.toOption.map f = some x) : r.toOption.isSome := by
  simpa using congrArg Option.isSome h

theorem success_view {α β : Type _} (r : Check α) (f : α → β) {x}
    (h : r.toOption.map f = some x) : f (success r (accepted_of_view r f h)).val = x := by
  cases r with | ok _ => exact Option.some.inj h | error _ => cases h

theorem NamedObligation.via (q : NamedObligation b key) {p : Prop} (hp : p)
    (e : originHolds q.claim = p) : q.Holds :=
  ((holds_origin q.claim).trans e).mpr hp

theorem NamedObligation.viaCurried (q : NamedObligation b key) {p : Prop} (hp : p)
    (e : curriedOrigin q.claim = p) : q.Holds :=
  q.via hp ((curriedOrigin_eq _).symm.trans e)

open Lean Elab Tactic in
/-- Simplify only the native right side. Submit the reverse equality
for kernel conversion without asking the elaborator to reduce the link. -/
scoped elab "lem_rfl" " using " "[" eqs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    let some (_, _, rhs) := (← Meta.whnf (← g.getType)).eq? | throwError "expected equality"
    let stx ← `(tactic| simp only [$eqs,*])
    let {ctx, simprocs, ..} ← mkSimpContext stx (eraseLocal := false)
    let (r, _) ← Meta.simp rhs ctx simprocs
    g.assign (← Meta.mkEqSymm (← r.getProof))
    replaceMainGoal []

/-- Infer the native statement from an ordinary Lean theorem. -/
scoped macro "lem_apply " hp:term : tactic =>
  `(tactic| exact NamedObligation.via _ $hp (by lem_rfl))

/-- Accept a theorem with individual Lean arguments in place of an environment. -/
scoped macro "lem_apply_curried " hp:term : tactic =>
  `(tactic| exact NamedObligation.viaCurried _ $hp (by lem_rfl))

/-- Rewrite the native theorem under its individual binders. -/
scoped macro "lem_apply_curried " hp:term " using " "[" eqs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| exact NamedObligation.viaCurried _ $hp (by lem_rfl using [$eqs,*]))

/-- Use proved function equations under the theorem's binders. -/
scoped macro "lem_apply " hp:term " using " "[" eqs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| exact NamedObligation.via _ $hp (by lem_rfl using [$eqs,*]))

/-- Reuse a checked equation without another conversion of the link. -/
scoped macro "lem_apply " hp:term " via " eq:term : tactic =>
  `(tactic| exact (NamedObligation.holds_eq _ $eq).mpr $hp)

private theorem saved_at {D : TypeModel} (e : w.types = D)
    (a : SavedBody w.runtime w.lookup key) (δ : TyEnv a.scheme.arity) :
    w.runtimeAt e a.scheme a.sym δ = @Term.value _ D _ _ (w.runtimeAt e) a.term δ := by
  cases e; exact a.agrees δ

/-- Check the scheme and actual typed body of a saved expansion. This works
for both the original definition and a certified inline replacement. -/
theorem Value.apply_saved {s : Scheme} (v : Value b key s) (a : SavedBody b.world.runtime b.world.lookup v.key)
    (body : Body b.world.frag s) (selected : a.expansion = ⟨s, body⟩) (δ : TyEnv s.arity) :
    v.apply δ = @Term.value _ w.types _ _ (b.world.runtimeAt b.files.extension.types_eq) body δ := by
  obtain ⟨s', c, h, u, eq⟩ := a
  change (⟨s', u⟩ : Expansion _) = ⟨s, body⟩ at selected
  cases selected
  have sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (v.found.symm.trans h))).2
  unfold Value.apply
  rw [sym]
  exact saved_at b.files.extension.types_eq ⟨_, c, h, body, eq⟩ δ

end Silmaril.Logic.Lem.Shallow

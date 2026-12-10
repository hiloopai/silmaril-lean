module

public import Silmaril.Logic.Lem.Shallow.Thms

/-! # Determinacy of Lem module paths and implicit expressions -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs.Resolution
open Core
variable {ns m n : Namespace} {p k j : Key}

theorem moduleAt (h : ns.ContainsModule p m) : ns.moduleAt p = some ⟨m, h⟩ := by
  induction h with
  | here => rfl
  | child found rest ih =>
    rw [Namespace.moduleAt]
    split
    · grind only
    · rename_i m' he
      cases Option.some.inj (he.symm.trans found)
      rw [ih]
      rfl

theorem resolve (h : ns.Resolves p k) (span : Surface.Span) :
    ns.resolve span p = .ok ⟨k, h⟩ := by
  induction h with
  | value found => rw [Namespace.resolve]; split <;> grind only
  | @child e m x xs k absent found rest ih =>
    cases xs with
    | nil => cases rest
    | cons y ys =>
      rw [Namespace.resolve]
      split
      · grind only
      · split
        · grind only
        · rename_i m' he
          cases Option.some.inj (he.symm.trans found)
          rw [ih]
          rfl

theorem module_unique (h : ns.ContainsModule p m) (g : ns.ContainsModule p n) : m = n :=
  congrArg Subtype.val (Option.some.inj ((moduleAt h).symm.trans (moduleAt g)))

theorem value_unique (h : ns.Resolves p k) (g : ns.Resolves p j) : k = j :=
  congrArg Subtype.val (Except.ok.inj ((resolve h default).symm.trans (resolve g default)))

theorem constructor_resolves (h : ns.constructorAt p = some k) : ns.Resolves p k := by
  induction p generalizing ns with
  | nil => cases h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [Namespace.constructorAt, Option.bind_eq_some_iff, guard] at h
      exact .value h.1
    | cons y ys =>
      simp [Namespace.constructorAt, Option.bind_eq_some_iff, guard, -List.lookup_eq_none_iff] at h
      obtain ⟨absent, _, hm, hk⟩ := h
      exact .child absent hm (ih hk)

theorem groups {paths ms ns'} (h : ModuleGroup ns paths ms) (g : ModuleGroup ns paths ns') :
    ms = ns' := by
  induction h generalizing ns' <;> cases g <;> grind only [module_unique]

theorem modules {target s a paths s₁ s₂ j₁ j₂}
    (h : Action target s (.modules a paths) s₁ j₁) (g : Action target s (.modules a paths) s₂ j₂) :
    s₁ = s₂ ∧ j₁ = j₂ := by
  cases h <;> cases g <;> grind only [active, adaptable, groups]

theorem moduleAlias {target s x path s₁ s₂ j₁ j₂}
    (h : Action target s (.moduleAlias x path) s₁ j₁) (g : Action target s (.moduleAlias x path) s₂ j₂) :
    s₁ = s₂ ∧ j₁ = j₂ := by
  cases h <;> cases g <;> grind only [active, adaptable, module_unique]

variable {w : World} {ls : List String} {e : Surface.ExprNode}
  {u v : Inference.Expr w.frag ls.length}

theorem unique (h : Resolved w ns ls e u) (g : Resolved w ns ls e v) : u = v := by
  induction h <;> cases g <;> grind only [value_unique]

theorem global_iff {path : Surface.Path} {s : Scheme} {c : w.frag.Const s} :
    Resolved w ns ls (.ident path) (.global c) ↔ path.root.val ∉ ls ∧
      ∃ k, ns.Resolves (components path) k ∧ w.lookup k = some ⟨s, c⟩ := by
  constructor
  · intro h
    cases h with
    | global _ hl hk hc => exact ⟨List.finIdxOf?_eq_none_iff.mp hl, _, hk, hc⟩
  · rintro ⟨hl, _, hk, hc⟩
    exact .global c (List.finIdxOf?_eq_none_iff.mpr hl) hk hc

theorem local_iff {path : Surface.Path} {i : Fin ls.length} :
    Resolved w ns ls (.ident path) (.var i) ↔ path.rest = [] ∧
      ls[i] = path.root.val ∧ ∀ j : Fin ls.length, j < i → ls[j] ≠ path.root.val := by
  constructor
  · intro h; cases h with | var hp hi => exact ⟨hp, List.finIdxOf?_eq_some_iff.mp hi⟩
  · rintro ⟨hp, hi⟩
    exact .var hp (List.finIdxOf?_eq_some_iff.mpr hi)

variable {ps : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
  {l : Linked w.frag ps.length ls.length}

theorem forget (stock : w.rules = none) (h : Resolved w ns ls e u)
    (g : Lowers w ns ps ls Γ e a l) : Inference.forget l = u := by
  -- Adapter rules can be transported from predecessor worlds. Exclude
  -- them there as well, using preservation of the policy by extensions.
  induction g
  case adapter | step => have hr := Extension.rules_eq ‹Extension _ w›; grind only
  case lam hd hp hg ih =>
    cases h with
    | lam _ simpleP _ body =>
      obtain ⟨name, ann, eq, hx, _⟩ := hp
      cases Option.some.inj (eq.symm.trans simpleP)
      cases hx
      exact congrArg Inference.Expr.lam (ih body)
  case letIn hb hr hg ih ik =>
    cases h with
    | letIn binding _ rhs body =>
      cases Option.some.inj (hb.symm.trans binding)
      exact congrArg₂ Inference.Expr.letIn (ih rhs) (ik body)
  all_goals cases h
  all_goals first
    | rfl
    | grind only [Inference.forget, value_unique]
    | simp only [Inference.forget]; congr <;> grind only

theorem check (h : Resolved w ns ls e u) (t : Term w.frag Γ a) :
    Inference.check Γ u a = some t ↔
      ∀ r : Term w.frag Γ a, Resolved w ns ls e (Inference.forget r.erase) ↔ r = t := by
  rw [Inference.check_eq_some_iff]
  constructor
  · rintro ⟨eq, unamb⟩ r
    exact ⟨fun g => unamb r t (unique g h) eq, fun rt => by rw [rt, eq]; exact h⟩
  · intro g
    refine ⟨unique ((g t).mpr rfl) h, ?_⟩
    intro r s hr hs
    exact ((g r).mp (hr.symm ▸ h)).trans ((g s).mp (hs.symm ▸ h)).symm

theorem stock_check (h : Resolved w ns ls e u) (stock : w.rules = none) (t : Term w.frag Γ a) :
    Inference.check Γ u a = some t ↔
      ∀ l, Lowers w ns ps ls Γ e a l ↔ l = t.erase := by
  rw [check h t]
  constructor
  · intro g l
    constructor
    · intro hl
      obtain ⟨r, rfl⟩ := hl.hasType.exists_term
      exact congrArg Term.erase ((g r).mp ((forget stock h hl).symm ▸ h))
    · rintro rfl
      exact ((g t).mpr rfl).lowers t.erase_typed rfl
  · intro g r
    constructor
    · exact fun hr => Term.erase_injective ((g r.erase).mp (hr.lowers r.erase_typed rfl))
    · rintro rfl
      exact (forget stock h ((g _).mpr rfl)).symm ▸ h

theorem principal {s b} (h : Principal w ns e s b) {n : Nat} (a : Ty n) :
    (∃! t : Term w.frag Fin.elim0 a, Resolved w ns [] e (Inference.forget t.erase)) ↔
      ∃ args, s.body.subst args = a := by
  obtain ⟨hr, hp⟩ := h
  obtain ⟨types, unamb⟩ := hp n a
  rw [← types]
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t, unique ht hr⟩
  · rintro ⟨t, ht⟩
    have ht' : Resolved w ns [] e (Inference.forget t.erase) := ht.symm ▸ hr
    exact ⟨t, ht', fun r hs => unamb r t (unique hs hr) ht⟩

open Shallow in
theorem find_value {target : Surface.Target} {reg : Registry} {fs : List Surface.File}
    {b : Build target reg w fs} {path : Key} {s : Scheme} (v : Value b path s) : value? b path s = some v := by
  unfold value?
  rw [resolve v.resolves]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some]
  split
  · grind only [Value.found]
  · rename_i a c h
    cases Option.some.inj (h.symm.trans v.found)
    simp

end Silmaril.Logic.Lem.Elaboration.Proofs.Resolution

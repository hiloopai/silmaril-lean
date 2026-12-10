module

public import Silmaril.Logic.Lem.Shallow.Thms
import Silmaril.Proofs.Logic.Lem.Resolution.Determinacy

/-!
# Determinacy of source resolution

Module actions and implicit expression resolution use the same judgments
in every linker policy. Type reconstruction also has to disambiguate
hidden instances. The equivalence with *all* `Lowers` derivations below
requires an adapter-free world and an implicitly resolvable expression.
-/

public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

variable {ns m n : Namespace} {p k j : Key}

/-- The module checker returns every declaratively justified lookup. -/
theorem Namespace.ContainsModule.moduleAt (h : ns.ContainsModule p m) :
    ns.moduleAt p = some ⟨m, h⟩ :=
  Proofs.Resolution.moduleAt h

/-- Value lookup is complete for the segmented path rules at any diagnostic span. -/
theorem Namespace.Resolves.resolve (h : ns.Resolves p k) (span : Surface.Span) :
    ns.resolve span p = .ok ⟨k, h⟩ :=
  Proofs.Resolution.resolve h span

theorem Namespace.ContainsModule.unique (h : ns.ContainsModule p m) (g : ns.ContainsModule p n) : m = n :=
  Proofs.Resolution.module_unique h g

theorem Namespace.Resolves.unique (h : ns.Resolves p k) (g : ns.Resolves p j) : k = j :=
  Proofs.Resolution.value_unique h g

/-- A constructor tag cannot override a shadowing value or select a different key. -/
theorem Namespace.constructorAt_resolves (h : ns.constructorAt p = some k) : ns.Resolves p k :=
  Proofs.Resolution.constructor_resolves h

theorem ModuleGroup.unique {paths ms ms'} (h : ModuleGroup ns paths ms) (g : ModuleGroup ns paths ms') :
    ms = ms' :=
  Proofs.Resolution.groups h g

/-- Grouped open, import and include actions have unique effects even in adapted scopes. -/
theorem Action.modules_unique {target s a paths s₁ s₂ j₁ j₂}
    (h : Action target s (.modules a paths) s₁ j₁) (g : Action target s (.modules a paths) s₂ j₂) :
    s₁ = s₂ ∧ j₁ = j₂ :=
  Proofs.Resolution.modules h g

theorem Action.alias_unique {target s x path s₁ s₂ j₁ j₂}
    (h : Action target s (.moduleAlias x path) s₁ j₁) (g : Action target s (.moduleAlias x path) s₂ j₂) :
    s₁ = s₂ ∧ j₁ = j₂ :=
  Proofs.Resolution.moduleAlias h g

variable {w : World} {ls : List String} {e : Surface.ExprNode}
  {u v : Inference.Expr w.frag ls.length}

/-- The nearest matching binder wins. Older binders may have the same spelling. -/
theorem Resolved.local_iff {path : Surface.Path} {i : Fin ls.length} :
    Resolved w ns ls (.ident path) (.var i) ↔ path.rest = [] ∧
      ls[i] = path.root.val ∧ ∀ j : Fin ls.length, j < i → ls[j] ≠ path.root.val :=
  Proofs.Resolution.local_iff

/-- A local root prevents global lookup even when the path is qualified. -/
theorem Resolved.global_iff {path : Surface.Path} {s : Scheme} {c : w.frag.Const s} :
    Resolved w ns ls (.ident path) (.global c) ↔ path.root.val ∉ ls ∧
      ∃ k, ns.Resolves (components path) k ∧ w.lookup k = some ⟨s, c⟩ :=
  Proofs.Resolution.global_iff

/-- The entire tree, including indices beneath binders and global identities, is forced. -/
theorem Resolved.unique (h : Resolved w ns ls e u) (g : Resolved w ns ls e v) : u = v :=
  Proofs.Resolution.unique h g

variable {ps : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}
  {l : Linked w.frag ps.length ls.length}

/-- Exact correspondence with independent Core typing for the ordinary implicit fragment. -/
theorem Resolved.lowers_iff (h : Resolved w ns ls e u) (stock : w.rules = none) :
    Lowers w ns ps ls Γ e a l ↔ HasType w.frag Γ l a ∧ Inference.forget l = u :=
  ⟨fun g => ⟨g.hasType, Proofs.Resolution.forget stock h g⟩, fun g => h.lowers g.1 g.2⟩

/-- Checking at a rigid type succeeds exactly for the unique reconstruction
of the source across all implicit resolution derivations. -/
theorem Resolved.check_iff_unique (h : Resolved w ns ls e u) (t : Term w.frag Γ a) :
    Inference.check Γ u a = some t ↔
      ∀ r : Term w.frag Γ a, Resolved w ns ls e (Inference.forget r.erase) ↔ r = t :=
  Proofs.Resolution.check h t

/-- Without adapter rules this characterizes *all* declarative lowerings,
including choices of hidden type arguments and lambda domains. -/
theorem Resolved.check_iff_unique_lowering (h : Resolved w ns ls e u) (stock : w.rules = none)
    (t : Term w.frag Γ a) :
    Inference.check Γ u a = some t ↔ ∀ l, Lowers w ns ps ls Γ e a l ↔ l = t.erase :=
  Proofs.Resolution.stock_check h stock t

/-- A principal unsigned body uniquely elaborates at exactly the instances
of its scheme. The competing terms need only resolve from the same source. -/
theorem Principal.resolved_instance_iff {s b} (h : Principal w ns e s b) {n : Nat} (a : Ty n) :
    (∃! t : Term w.frag Fin.elim0 a, Resolved w ns [] e (Inference.forget t.erase)) ↔
      ∃ args, s.body.subst args = a :=
  Proofs.Resolution.principal h a

end Silmaril.Logic.Lem.Elaboration

namespace Silmaril.Logic.Lem.Shallow

open Core Elaboration
variable {target : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  {b : Build target reg w fs} {path : Key} {s r : Scheme}

/-- Every witness of a public value is returned by the actual shallow lookup. -/
theorem Value.find (v : Value b path s) : value? b path s = some v :=
  Elaboration.Proofs.Resolution.find_value v

theorem Value.unique (v u : Value b path s) : v = u :=
  Option.some.inj (v.find.symm.trans u.find)

theorem Value.scheme_unique (v : Value b path s) (u : Value b path r) : s = r := by
  have eq := congrArg b.world.lookup (v.resolves.unique u.resolves)
  exact congrArg Sigma.fst (Option.some.inj (v.found.symm.trans (eq.trans u.found)))

end Silmaril.Logic.Lem.Shallow

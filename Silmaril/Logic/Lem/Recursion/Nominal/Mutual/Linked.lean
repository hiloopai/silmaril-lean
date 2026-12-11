module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Recovery
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Recovery

/-! # Equations for a named traversal in a completed development -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules} {t : Surface.Target}

theorem Owns.union (l : Owns P r) (h : Owns P q) (eq : r.target = q.target) : Owns P (r.union q eq) :=
  Proofs.owns_union l h eq

theorem Owns.standard (p : Standard.Prepared t) : Owns p.groups p.rules :=
  Proofs.standard p

theorem Owns.collect : Owns P (Collect.rules P t) := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

theorem Owns.predicate : Owns P (Predicate.rules P t) := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

theorem Owns.adapter (p : Standard.Prepared t) : Owns p.groups ((rules p.groups t).union p.rules rfl) :=
  (owns _ _).union (.standard p) rfl

/-- Any public member identifies a complete family of equations at
the completed runtime. No condition on the result of elaborating
a particular body, or on the function's computed values, is needed. -/
theorem Site.linked {D fs k} {b : DevelopmentWith r D fs} (l : Site b k) (ok : Owns P r) :
    Nonempty (Linked l P) :=
  Proofs.linked l ok

/-- To prove a property of a public recursive function it suffices to
check the residual at each constructor in the original declaring scope.
The child table used in the step is arbitrary. The hypotheses range
over the results on the actual nested fields and all parameter values. -/
theorem Exports.inductionOn
    {a : Family} {s : Scope} {w v : Elaboration.Frame} {b : Code w.frag a}
    {h : a.G.Realizes w.types}
    (u : Exports w v s b h) (δ : TyEnv 0)
    (P : (i : a.Id) → @Val _ w.types δ (a.self i) → a.R (I := w.types) δ i → Prop)
    (step : ∀ i c xs (f : a.Table (I := w.types) δ),
      (∀ j, Datatype.Field.All Fin.elim0 δ (fun k y => P k y (f k y)) (a.G.field i c j) (xs j)) →
      P i (h.make Fin.elim0 δ i c xs)
        (fun vs => (b i c).eval δ w.runtime xs vs (fun j r => r.value δ Collect.standard f (xs j)))) :
    ∀ i x, P i x (table δ (v.runtimeAt u.same) u.symbol i x) :=
  Proofs.inductionOn u δ P step

/-- A written result annotation recovers the entire matched family,
its permutation of the source and the member at this position. -/
theorem Rows.annotated {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (u : Rows a s bs) (k : Fin bs.length) (ann : (bs.get k).annotation ≠ none) :
    ∃ m covers i, u = .matched m covers ∧ (m i).index = k :=
  Proofs.annotated u k ann

/-- Every unsigned binding has exactly the local environment and
residual used by a particular constructor equation. This needs no
assumption about which recognition procedure was run. -/
theorem Rows.unsigned {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    (u : Rows a s bs) (k : Fin bs.length) (bare : (bs.get k).annotation = none) :
    ∃ post i c, ∃ e : Equation a i c s bs post,
      e.index = k ∧ u.env i c = e.env ∧ u.residual i c = e.residual :=
  Proofs.unsigned u k bare

namespace Split

/-- Every label specialization keeps the preceding parameters and both
nominal carriers of the original function, including their sizes. -/
theorem labeledType_subst {n k} (xs : Fin k → Ty 0) (σ : Fin 1 → Ty n)
    (c d : TypeCtor) (s : Fin c.numArity → Nat) (t : Fin d.numArity → Nat)
    (u : Fin c.arity → Ty 0) (v : Fin d.arity → Ty 0) :
    let a := Ty.named c s u
    let b := Ty.named d t v
    (labeledType? k (Ty.arrows xs (.arr a b))).map (·.subst σ) =
      some (Ty.arrows (fun j => (xs j).subst Fin.elim0)
        (.arr (.list (.prod (σ 0) (a.subst Fin.elim0))) (.list (.prod (σ 0) (b.subst Fin.elim0))))) :=
  Proofs.labeledType_subst xs σ c d s t u v

end Split

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual

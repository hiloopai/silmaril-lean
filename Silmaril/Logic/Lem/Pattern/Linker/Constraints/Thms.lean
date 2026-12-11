module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Constraints.Typing
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # All-arm typing at every solution of the combined constraints -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints
open Core Elaboration
open Inference.Pattern (decode)

variable {n : Nat} {w : World} {ns : Namespace} {rows : Expression.Rows}
  {t : Table w ns n rows} {extra : Equations n} (s : Solution t extra)
  {ps : List String} (δ : Fin n → Ty ps.length) (ρ : Nat → Ty ps.length)

/-- In particular, if the extra equations include the scrutinee at
`input`, it lowers and has that type in the decoded context. -/
theorem Solution.use_typed {e : Surface.Expr} (u : Use w ns n e) (a : TypeExpr n)
    (h : u.atType a ⊆ extra ++ t.equations) :
    let τ := decode δ (s.assign δ ρ)
    let Γ := fun i => τ (context u.locals i)
    let code := u.generate.link (s.assign δ ρ)
    HasType w.frag Γ code (τ a) ∧ Lowers w ns ps (u.locals.map Prod.fst) Γ e.val (τ a) code :=
  Proofs.use_typed s δ ρ u a h

/-- Every original arm, including a shadowed one, has a lowering
at the common result under all interpretations of residual variables.
This concerns the proposed scopes. The pattern checker separately
validates those bindings and the views at the chosen signature. -/
theorem Solution.all_rows (row : Surface.Pattern × Surface.Expr) (h : row ∈ rows) :
    ∃ a ∈ t.arms, a.row = row ∧
      let τ := decode δ (s.assign δ ρ)
      let Γ := fun i => τ (context a.body.locals i)
      let code := a.body.generate.link (s.assign δ ρ)
      (∀ c ∈ a.shape, τ c.1 = τ c.2) ∧ HasType w.frag Γ code (τ result) ∧
        Lowers w ns ps (a.body.locals.map Prod.fst) Γ row.2.val (τ result) code :=
  Proofs.all_rows s δ ρ row h

/-- For fixed enclosing parameters, agreement on a visible exported type
forces agreement on the entire allocated interval of type variables. -/
theorem Solution.determines (a : TypeExpr n) (h : s.visible a) (σ : Nat → Ty ps.length)
    (eq : decode δ (s.assign δ ρ) a = decode δ (s.assign δ σ) a) :
    ∀ i < t.next, s.assign δ ρ i = s.assign δ σ i :=
  Proofs.determines s δ ρ a h σ eq

/-- For every principal solution, visibility is equivalent to determination
by the whole proposed type under arbitrary solutions and assignments.
The enclosing type parameters are shared. -/
theorem Solution.visible_iff (a : TypeExpr n) : s.visible a ↔ t.DeterminedBy extra a :=
  Proofs.visible_iff s a

/-- At file scope, the collected equations must also have a solution.
All lexical children, coverage and overload choices are checked separately. -/
theorem Table.generalize_iff (t : Table w ns 0 rows) (extra : Equations 0) (a : TypeExpr 0) :
    (t.generalize extra a).isSome ↔ (∃ μ, Inference.Solves μ (extra ++ t.equations)) ∧
      t.DeterminedBy extra a :=
  Proofs.generalize_iff t extra a

/-- Local inference accepts only a visible type with no residual variables.
Every allocated variable then has a unique interpretation for the given rigid parameters. -/
theorem Solution.determined_of_closed (a : TypeExpr n) (h : s.visible a)
    (closed : (a.subst s.subst).vars = []) (σ : Nat → Ty ps.length) :
    ∀ i < t.next, s.assign δ ρ i = s.assign δ σ i := by
  apply s.determines δ ρ a h σ
  unfold Solution.assign
  rw [← Inference.Pattern.decode_subst, ← Inference.Pattern.decode_subst, Inference.Pattern.decode_eq_iff, closed]
  simp

/-- Every specialization of the proposed scheme gives an assignment for
`all_rows` and `use_typed`. -/
theorem Solution.specialize {t : Table w ns 0 rows} {extra : Equations 0}
    (s : Solution t extra) (a : TypeExpr 0)
    (args : Fin (Inference.Pattern.scheme (a.subst s.subst)).arity → Ty ps.length) :
    ∃ ρ : Nat → Ty ps.length, decode Fin.elim0 (s.assign Fin.elim0 ρ) a =
      (Inference.Pattern.scheme (a.subst s.subst)).body.subst args :=
  Proofs.specialize s a args

/-- For ordinary and mixed pattern proposals alike, the exported
scheme admits exactly the interpretations of unifiers of the collected
equations. This statement does not assert coverage or instance availability. -/
theorem Table.generalize_instances {t : Table w ns 0 rows} {extra : Equations 0}
    {u : TypeExpr 0} {sig : Scheme} (ok : t.generalize extra u = some sig) {m : Nat} (a : Ty m) :
    (∃ args, sig.body.subst args = a) ↔
      ∃ μ ρ, Inference.Solves μ (extra ++ t.equations) ∧ Inference.Pattern.decode Fin.elim0 ρ (u.subst μ) = a :=
  Proofs.generalize_instances ok a

/-- Destructuring a local value and matching it in one arm give the
same constraints, fresh-variable interval and failure behavior. -/
theorem constrainMixed_letIn {obs : @Observations w.types}
    (R : @Resolver w.types obs _ w.runtime n) (fuel : Nat) (l : Bindings n)
    (span : Surface.Span) (b : Surface.Binding Surface.Expr) (body : Surface.Expr) (t : TypeExpr n) :
    let binding := Expression.localBinding R b
    constrainMixed R ns fuel l ⟨span, .letIn b body⟩ t =
      constrainMixed R ns fuel l ⟨span, .cases (some binding.2) [(binding.1, body)]⟩ t := by
  cases fuel <;> rfl

/-- A local function constrains its first parameter in a fresh arm scope.
The curried tail sees that arm's bindings and the inherited outer scope. -/
theorem constrainMixed_lambda {obs : @Observations w.types}
    (R : @Resolver w.types obs _ w.runtime n) (fuel : Nat) (l : Bindings n)
    (s : Surface.Span) (p : Surface.Pattern) (ps : List Surface.Pattern) (body : Surface.Expr) (t : TypeExpr n) :
    constrainMixed R ns fuel l ⟨s, .lambda (p :: ps) body⟩ t =
      constrainMixed R ns fuel l ⟨s, .cases none [(p, curry ps body)]⟩ t := by
  cases fuel <;> rfl

/-- At the same source arity, the tuple equation constrains each
component in order, for every interpretation of the type variables.
Different arities still require the separate source grouping check. -/
theorem product_eq_iff {m : Nat} (δ : Fin n → Ty m) (ρ : Nat → Ty m)
    (xs ys : List (TypeExpr n)) (arity : xs.length = ys.length) :
    (product xs).map (decode δ ρ) = (product ys).map (decode δ ρ) ↔
      xs.map (decode δ ρ) = ys.map (decode δ ρ) :=
  Proofs.product_eq_iff δ ρ xs ys arity

/-- Any solution of the monomorphic proposal equations agrees on every
allocated variable, including instances that do not occur in the result. -/
theorem Shape.Closed.unique {st : Shape n} (u : st.Closed) {σ : Inference.Subst (@Inference.Head.arity n)}
    (h : Inference.Solves σ st.equations) (i : Nat) (hi : i < st.next) : σ i = u.subst i :=
  Proofs.unique u h i hi

/-- Exact for the finite equations. Neither instance availability nor
exhaustiveness follows from unification. -/
theorem Shape.solveClosed_iff (st : Shape n) : st.solveClosed.isSome ↔ st.Determined :=
  Proofs.solveClosed_iff st

end Silmaril.Logic.Lem.Pattern.Linker.Constraints

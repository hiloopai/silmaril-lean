module

public import Silmaril.Logic.SqlOperator.Defs
import Silmaril.Proofs.Logic.SqlOperator.Laws

/-!
# SQL operator institution: room functor

Packages `SqlOpSig BaseSorts` with its sentence functor, model functor and
satisfaction condition into a room functor `institution : SqlOpSig BaseSorts ⥤ Room`,
proving all institution laws.

## Main definitions

* `institution BaseSorts`: the SQL operator institution as a functor into rooms.
* `inst BaseSorts`: the same institution as a bundled `Inst`.

## Main results

* `Body.holds_translate`: the satisfaction condition for sentence bodies.
* `Sentence.valid_translate`: the satisfaction condition for universal sentences.
* `Expr.eval_translate`: evaluation commutes with translation.
* `Expr.translate_id`, `Expr.translate_comp`: expression translation is functorial.
* `Body.translate_id`, `Body.translate_comp`: body translation is functorial.
* `Interp.reduct_id`, `Interp.reduct_comp`: model reduct is functorial.

## Scope and boundaries

**Covered (this PR).**
* Typed scalar operators with arity `Fin n → BaseSorts`, preserving the many-sorted
  EQ convention.
* Collation comparisons (binary, same sort) as sentence atoms.
* Aggregate symbols (input + output sort; folding semantics in the interpretation).
* Fallible evaluation (`Option` for partial definedness: cast errors, division
  by zero, type mismatches), documented on `Atomic.holds`.  SQL NULL semantics
  require a three-valued carrier (follow-up).
* Full satisfaction condition proved for the scalar+collation expression fragment.

**Not covered (follow-up).**
* Wire to `RelationalQuery.institution` (compose operator + schema signatures).
* Wire to the SQLite-specific `CatalogObjects` (collation/function decls as a
  concrete `SqlOpSig Affinity`).
* SQL NULL as a carrier value with three-valued propagation (`NOT NULL = NULL`,
  `NULL AND FALSE = FALSE`), requiring an explicit `UNKNOWN` truth value.
* Subtyping / coercion-based sort morphisms (order-sorted SQL).
* Window functions (require a richer aggregate model with OVER clauses).
* Wire to the AST PR (d3260f81) when its API is ready, providing canonical
  operator-signature aliases.
-/

@[expose] public section

namespace Silmaril.Logic.SqlOperator

open CategoryTheory Silmaril.Logic.Institution

universe u

variable (BaseSorts : Type u)

/-! ### Room functor -/

/-- The room of the SQL operator institution at a signature `S`: sentences are
universally quantified formulas over typed contexts, models are interpretations
(discrete category), satisfaction is `Sentence.valid`. -/
def room (S : SqlOpSig BaseSorts) : Room.{u, u + 1, u + 1} :=
  ⟨Sentence S,
   Cat.of (Discrete (Interp S)),
   fun M φ => φ.valid (Discrete.as M)⟩

/-- The corridor of a signature morphism `σ : S ⟶ T`. -/
def corridor {S T : SqlOpSig BaseSorts} (σ : S ⟶ T) :
    room BaseSorts S ⟶ room BaseSorts T :=
  ⟨Sentence.translate σ,
   Discrete.functor fun M => Discrete.mk (Interp.reduct σ (Discrete.as M)),
   fun M φ => Sentence.valid_translate σ (Discrete.as M) φ⟩

theorem corridor_id (S : SqlOpSig BaseSorts) :
    corridor BaseSorts (𝟙 S) = 𝟙 (room BaseSorts S) := by
  apply Room.hom_ext (funext Sentence.translate_id)
  exact Proofs.discreteFunctor_ext fun M =>
    congrArg Discrete.mk (Interp.reduct_id (Discrete.as M))

theorem corridor_comp {S T U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U) :
    corridor BaseSorts (σ ≫ τ) = corridor BaseSorts σ ≫ corridor BaseSorts τ := by
  apply Room.hom_ext (funext (Sentence.translate_comp σ τ))
  exact Proofs.discreteFunctor_ext fun M =>
    congrArg Discrete.mk (Interp.reduct_comp σ τ (Discrete.as M))

/-- **The SQL operator institution**: a functor `SqlOpSig BaseSorts ⥤ Room`.

Sentences are universally quantified scalar+collation formulas over typed
contexts.  Models are interpretations (carriers + operations), forming a
discrete category.  Satisfaction means that the formula body holds for every
variable assignment.  The satisfaction condition (`Sentence.valid_translate`)
ensures truth is invariant under change of notation, as required by
Goguen–Burstall, Definition 1. -/
def institution : SqlOpSig BaseSorts ⥤ Room.{u, u + 1, u + 1} where
  obj := room BaseSorts
  map := corridor BaseSorts
  map_id := corridor_id BaseSorts
  map_comp := corridor_comp BaseSorts

/-- The SQL operator institution as a bundled `Inst`. -/
def inst : Inst.{u + 1, u, u, u + 1, u + 1} :=
  ⟨SqlOpSig BaseSorts, institution BaseSorts⟩

end Silmaril.Logic.SqlOperator

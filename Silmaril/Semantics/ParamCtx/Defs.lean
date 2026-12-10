module

/-! # Host parameter contexts

A *host parameter context* carries the categorical structure of parameterized
statement families.  It is separated from the evaluator category (§9b81aa24)
and from syntax/slot ownership.

## Structures

* **`SubstSystem`**: contexts, variables, expressions and simultaneous
  substitution, satisfying the relative-monad laws (Altenkirch–Chapman–Uustalu).
* **`IndexedFamily`** and **`IndexedFamily.Hom`**: pairs `(I, F : I → Type)`
  and their morphisms (a base map plus fibrewise transport), forming a category.
* **`FamilyAction`**: a statement family `Stmt : Ctx → Type` on which
  substitutions act covariantly with identity and composition laws.
* **`EnvContra`**: an environment family `Env : Ctx → Type` on which
  renamings act contravariantly (a presheaf on the renaming category).
* **`FamilyAction.Elements`**: the category-of-elements construction: objects
  are (context, statement) pairs, morphisms are substitution-compatible maps.

## Two categorical views

An *indexed family* `(I, F : I → Type)` captures the data: an index type
whose elements name parameters, and for each parameter name, a fibre type.
Morphisms reindex the base and transport fibres.

A *context action* (a `SubstSystem` plus a `FamilyAction`) captures the
syntax: contexts name parameter sets, substitutions transform variables to
expressions, and statement families transform covariantly.

Both are useful; they differ in generality and in what they prescribe:
- An indexed-family morphism `(f, lift)` says nothing about syntax or
  substitution; it is a plain reindexing with compatible fibrewise data.
- A substitution system carries a specific expression language and its algebra.

A parameter context alone does not prescribe slot numbers under a nontrivial
permutation of variables; metadata-preserving maps carry explicit hypotheses
(see `SubstSystem.MonotoneRen`).

## Variance

- Substitutions on expressions: covariant
- Substitutions on statements: covariant
- Renamings on environments: contravariant
- Bijections on languages: groupoid

The invertible fragment of the renaming category recovers the groupoid of
bijections (`Silmaril.Semantics.Reindex`).

## Sorted generalization

This file handles the *unsorted* (untyped) case: each context has a single
variable type `Var Γ` and a single expression type `Expr Γ`.  The *sorted*
(typed) case—where variables and expressions carry a type index, as in
`Silmaril.Calculi.TypedLambda.Substitution` with `Tuple (Term S Δ) Γ`—
generalizes by replacing `Var Γ` and `Expr Γ` with families
`Var Γ : Sort → Type` and `Expr Γ : Sort → Type`, and substitutions become
dependent maps `∀ s, Var Γ s → Expr Δ s`.

## Concrete instantiation paths

The generic structures here are designed as plug-in targets.  Concrete
siblings provide types that instantiate or will instantiate them:

- **`RenamingSystem`** ← `Silmaril.SQLite.Relational.Substitution.Expr.rename`
  (#9840, merged): `rename_id` and `rename_comp` are exactly the two
  functoriality laws.  `Ctx` is the parameter type, `Var` is identity,
  `Expr` is `Substitution.Expr`.  The `close_rename` law
  (`(e.rename f).close env = e.close (env ∘ f)`) witnesses contravariant
  environment reindexing (`EnvContra`).
- **`RenamingSystem`** ← planned `Expr.mapParam` on
  `Silmaril.SQLite.SQL.Syntax.Expr` (#9815 `Param` dimension): the
  independently parametric `| param (p : Param)` constructor admits a
  functorial `mapParam : (P → Q) → Expr … P → Expr … Q` once the AST
  traversal lands.
- **`IndexedFamily`** ← `Fin n` parameter slots with
  `SlotInfo` / `TotalBinding n Value` from
  `Silmaril.SQLite.Relational.Parameter` (#9858):
  `Idx := Fin n`, `Family := fun _ => Value` or per-slot metadata.
- **`EnvContra.fnEnv`** ← `TotalBinding n Value = Fin n → Value` (#9858)
  reindexed by renaming slot indices.
- **`SubstSystem`** ← future expression-level substitution
  (`(P → Expr Q) → Expr P → Expr Q`) with relative-monad laws.  Current
  siblings model parameter *binding* (Lit-map, parameters → scalar values),
  not symbolic expression substitution; the upgrade path is documented in
  `RenamingSystem`.

No import dependencies on sibling modules exist: this module is generic and
the instantiations above are future follow-ups.

## Instance

`simpleSubstSystem` gives a checked non-trivial instance: simple arithmetic
expressions over `Fin n` variables, with identity and associative substitution
proved by structural induction.
-/

@[expose] public section

namespace Silmaril.Semantics.ParamCtx

universe u v w

-- ============================================================================
-- § 1  Substitution systems (relative monads)
-- ============================================================================

/-- A **substitution system** (abstract clone / relative monad) over a type of
parameter contexts.

* `Ctx` names parameter contexts (e.g. `Nat` indexing `Fin n`-contexts).
* `Var Γ` is the set of variable names in context `Γ`.
* `Expr Γ` is the set of expressions with free variables in `Γ`.
* `var` embeds variables as expressions (the unit).
* `bind` extends a variable-to-expression map to an expression-to-expression
  map (the Kleisli extension).

The three laws (`bind_var`, `bind_at_var`, `bind_assoc`) are the
relative-monad laws. They make `Ctx` a category with morphisms
`Var Γ → Expr Δ` (simultaneous substitutions), identity `var` and
composition `fun x => bind τ (σ x)`. -/
structure SubstSystem where
  /-- The type of contexts. -/
  Ctx : Type u
  /-- Variables in context `Γ`. -/
  Var : Ctx → Type v
  /-- Expressions with free variables in `Γ`. -/
  Expr : Ctx → Type w
  /-- Embed a variable as an expression (the unit). -/
  var : {Γ : Ctx} → Var Γ → Expr Γ
  /-- Extend a variable-to-expression map over all expressions
  (the Kleisli extension). -/
  bind : {Γ Δ : Ctx} → (Var Γ → Expr Δ) → Expr Γ → Expr Δ
  /-- Right unit: `bind var = id` (substituting variables for themselves is the
  identity). -/
  bind_var : ∀ {Γ : Ctx} (e : Expr Γ), bind var e = e
  /-- Left unit: `bind σ (var x) = σ x` (substituting into a variable
  expression yields the substitution's value at that variable). -/
  bind_at_var : ∀ {Γ Δ : Ctx} (σ : Var Γ → Expr Δ) (x : Var Γ),
    bind σ (var x) = σ x
  /-- Associativity: sequential substitution equals single substitution with
  composed map (`bind τ ∘ bind σ = bind (bind τ ∘ σ)`). -/
  bind_assoc : ∀ {Γ Δ Θ : Ctx} (σ : Var Γ → Expr Δ) (τ : Var Δ → Expr Θ)
    (e : Expr Γ), bind τ (bind σ e) = bind (fun x => bind τ (σ x)) e

namespace SubstSystem

variable (S : SubstSystem.{u, v, w})

-- § 1a  Simultaneous substitutions

/-- A simultaneous substitution from `Γ` to `Δ`: for each variable of `Γ`,
an expression in `Δ`. -/
abbrev Subst (Γ Δ : S.Ctx) := S.Var Γ → S.Expr Δ

/-- The identity substitution: each variable maps to itself as an
expression. -/
def idSubst (Γ : S.Ctx) : S.Subst Γ Γ := S.var

/-- Composition of substitutions: apply `σ` then `τ`.  The result maps each
variable `x` of `Γ` to `bind τ (σ x)` in `Θ`. -/
def compSubst {Γ Δ Θ : S.Ctx} (τ : S.Subst Δ Θ) (σ : S.Subst Γ Δ) :
    S.Subst Γ Θ :=
  fun x => S.bind τ (σ x)

@[simp] theorem compSubst_idSubst {Γ Δ : S.Ctx} (σ : S.Subst Γ Δ) :
    S.compSubst (S.idSubst Δ) σ = σ :=
  funext fun x => S.bind_var (σ x)

@[simp] theorem idSubst_compSubst {Γ Δ : S.Ctx} (σ : S.Subst Γ Δ) :
    S.compSubst σ (S.idSubst Γ) = σ :=
  funext fun x => S.bind_at_var σ x

theorem compSubst_assoc {Γ Δ Θ Ξ : S.Ctx} (ρ : S.Subst Θ Ξ) (τ : S.Subst Δ Θ)
    (σ : S.Subst Γ Δ) :
    S.compSubst (S.compSubst ρ τ) σ = S.compSubst ρ (S.compSubst τ σ) :=
  funext fun x => (S.bind_assoc τ ρ (σ x)).symm

/-- Apply a substitution to an expression (notation for `bind`). -/
abbrev substExpr {Γ Δ : S.Ctx} (σ : S.Subst Γ Δ) : S.Expr Γ → S.Expr Δ :=
  S.bind σ

-- § 1b  Renamings

/-- A variable renaming from `Γ` to `Δ`: a map of variable names. -/
abbrev Ren (Γ Δ : S.Ctx) := S.Var Γ → S.Var Δ

/-- Apply a renaming to an expression: substitute each variable by the
renamed variable. -/
def rename {Γ Δ : S.Ctx} (ρ : S.Ren Γ Δ) : S.Expr Γ → S.Expr Δ :=
  S.bind (S.var ∘ ρ)

/-- Embed a renaming as a substitution. -/
def renToSubst {Γ Δ : S.Ctx} (ρ : S.Ren Γ Δ) : S.Subst Γ Δ := S.var ∘ ρ

@[simp] theorem rename_at_var {Γ Δ : S.Ctx} (ρ : S.Ren Γ Δ) (x : S.Var Γ) :
    S.rename ρ (S.var x) = S.var (ρ x) :=
  S.bind_at_var _ x

theorem rename_id {Γ : S.Ctx} (e : S.Expr Γ) : S.rename id e = e :=
  S.bind_var e

theorem rename_comp {Γ Δ Θ : S.Ctx} (ρ : S.Ren Γ Δ) (ρ' : S.Ren Δ Θ)
    (e : S.Expr Γ) :
    S.rename ρ' (S.rename ρ e) = S.rename (ρ' ∘ ρ) e := by
  show S.bind (S.var ∘ ρ') (S.bind (S.var ∘ ρ) e) = S.bind (S.var ∘ (ρ' ∘ ρ)) e
  rw [S.bind_assoc]
  congr 1; funext x; exact S.bind_at_var _ (ρ x)

/-- A renaming composed with a substitution. -/
theorem rename_subst {Γ Δ Θ : S.Ctx} (ρ : S.Ren Γ Δ) (σ : S.Subst Δ Θ)
    (e : S.Expr Γ) :
    S.bind σ (S.rename ρ e) = S.bind (σ ∘ ρ) e := by
  show S.bind σ (S.bind (S.var ∘ ρ) e) = S.bind (σ ∘ ρ) e
  rw [S.bind_assoc]
  congr 1; funext x; exact S.bind_at_var σ (ρ x)

-- § 1c  Closed contexts

/-- A context `Γ` is *closed* when it has no variables: every purported
variable leads to `False`. -/
def Closed (Γ : S.Ctx) : Prop := S.Var Γ → False

/-- In a closed context, all substitutions agree (vacuously). -/
theorem closed_subst_eq {Γ Δ : S.Ctx} (hΓ : S.Closed Γ)
    (σ₁ σ₂ : S.Subst Γ Δ) (e : S.Expr Γ) :
    S.bind σ₁ e = S.bind σ₂ e :=
  congrArg (fun σ => S.bind σ e) (funext fun x => False.elim (hΓ x))

/-- A closed expression is fixed by any substitution that returns to the same
context. -/
theorem closed_bind_self {Γ : S.Ctx} (hΓ : S.Closed Γ)
    (σ : S.Subst Γ Γ) (e : S.Expr Γ) : S.bind σ e = e := by
  rw [show σ = S.var from funext fun x => False.elim (hΓ x), S.bind_var]

end SubstSystem

-- ============================================================================
-- § 1½  Renaming systems (the renaming fragment)
-- ============================================================================

/-- A **renaming system**: the renaming-only fragment of a substitution system.

Provides contexts, variables, expressions, variable embedding, and a
functorial renaming operation.  No Kleisli extension (`bind`) is required,
so this captures systems that support parameter renaming but not full
simultaneous expression substitution.

A concrete example is `Silmaril.SQLite.Relational.Substitution.Expr` with
its `rename` operation and functorial laws (`rename_id`, `rename_comp`).
That module models parameter *binding* (parameters → scalar values via
`close`), which is weaker than expression substitution but still carries the
renaming functor.

Every `SubstSystem` gives a `RenamingSystem` via `SubstSystem.toRenamingSystem`. -/
structure RenamingSystem where
  /-- The type of contexts. -/
  Ctx : Type u
  /-- Variables in context `Γ`. -/
  Var : Ctx → Type v
  /-- Expressions with free variables in `Γ`. -/
  Expr : Ctx → Type w
  /-- Embed a variable as an expression. -/
  var : {Γ : Ctx} → Var Γ → Expr Γ
  /-- Rename variables in an expression.  Functorial: `rename id = id` and
  `rename (ρ' ∘ ρ) = rename ρ' ∘ rename ρ`. -/
  rename : {Γ Δ : Ctx} → (Var Γ → Var Δ) → Expr Γ → Expr Δ
  /-- Renaming at a variable equals the embedded renamed variable. -/
  rename_at_var : ∀ {Γ Δ : Ctx} (ρ : Var Γ → Var Δ) (x : Var Γ),
    rename ρ (var x) = var (ρ x)
  /-- The identity renaming is the identity on expressions. -/
  rename_id : ∀ {Γ : Ctx} (e : Expr Γ), rename id e = e
  /-- Renaming composes covariantly. -/
  rename_comp : ∀ {Γ Δ Θ : Ctx} (ρ : Var Γ → Var Δ) (ρ' : Var Δ → Var Θ)
    (e : Expr Γ), rename ρ' (rename ρ e) = rename (ρ' ∘ ρ) e

namespace RenamingSystem

variable (R : RenamingSystem.{u, v, w})

/-- A variable renaming from `Γ` to `Δ`. -/
abbrev Ren (Γ Δ : R.Ctx) := R.Var Γ → R.Var Δ

end RenamingSystem

/-- Every substitution system gives a renaming system: `rename` is
`bind (var ∘ ρ)` and the laws follow from the relative-monad axioms. -/
def SubstSystem.toRenamingSystem (S : SubstSystem.{u, v, w}) :
    RenamingSystem.{u, v, w} where
  Ctx := S.Ctx
  Var := S.Var
  Expr := S.Expr
  var := S.var
  rename := S.rename
  rename_at_var := S.rename_at_var
  rename_id := S.rename_id
  rename_comp := S.rename_comp

-- ============================================================================
-- § 2  Indexed families
-- ============================================================================

/-- An **indexed family**: a pair of a type `Idx` (the index / parameter-name
space) and a type family `Family : Idx → Type` (the fibre at each index).

An n-parameter indexed statement is `⟨Fin n, Stmt⟩` where `Stmt i` is the
statement at parameter `i`.  An arbitrary-index family uses any type as `Idx`.

**Distinction from context actions.** An indexed family captures the shape of
the data (which fibres sit over which indices) without prescribing any
expression language or substitution algebra.  A `SubstSystem` together with a
`FamilyAction` additionally equips the family with a specific syntax of
simultaneous substitution and its laws. -/
structure IndexedFamily where
  /-- The index type (parameter names). -/
  Idx : Type u
  /-- The family of types at each index. -/
  Family : Idx → Type v

namespace IndexedFamily

/-- A **morphism of indexed families**: a base map between index types together
with a fibrewise transport.  The pair `(base, fiber)` says: each old index
`i` becomes `base i`, and each element of the old fibre `F i` is sent to the
new fibre `G (base i)`.

This is the morphism of the total-space / Grothendieck-construction category
of elements style. -/
structure Hom (A B : IndexedFamily.{u, v}) where
  /-- The map on index types. -/
  base : A.Idx → B.Idx
  /-- The fibrewise transport. -/
  fiber : ∀ i : A.Idx, A.Family i → B.Family (base i)

/-- The identity morphism of indexed families. -/
@[simp] def Hom.id (A : IndexedFamily.{u, v}) : Hom A A where
  base := _root_.id
  fiber _ := _root_.id

/-- Composition of indexed-family morphisms. -/
@[simp] def Hom.comp {A B C : IndexedFamily.{u, v}} (g : Hom B C)
    (f : Hom A B) : Hom A C where
  base := g.base ∘ f.base
  fiber i := g.fiber (f.base i) ∘ f.fiber i

@[simp] theorem Hom.id_comp {A B : IndexedFamily.{u, v}} (f : Hom A B) :
    Hom.comp f (Hom.id A) = f := rfl

@[simp] theorem Hom.comp_id {A B : IndexedFamily.{u, v}} (f : Hom A B) :
    Hom.comp (Hom.id B) f = f := rfl

theorem Hom.comp_assoc {A B C D : IndexedFamily.{u, v}}
    (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    Hom.comp (Hom.comp h g) f = Hom.comp h (Hom.comp g f) := rfl

/-- The indexed family of a substitution system at context `Γ`: the variables
are the index, the expressions (or any family) are the fibres.  Each `Γ`
gives a different indexed family; renamings connect them. -/
def ofVar (S : SubstSystem.{u, v, w}) (Γ : S.Ctx) : IndexedFamily.{v, w} where
  Idx := S.Var Γ
  Family _ := S.Expr Γ

end IndexedFamily

-- ============================================================================
-- § 3  Family actions
-- ============================================================================

/-- A **family action** of a substitution system on a statement family.
Substitutions act covariantly: a substitution `σ : Γ → Expr Δ` sends
statements in `Γ` to statements in `Δ`.

The two laws (`act_var` and `act_comp`) make `Stmt` a functor from the Kleisli
category of `S` to `Type`.  To build a `FamilyAction`, factor these two proofs
against your statement substitution worker: prove that your `act` fixes
statements under the identity substitution, and that sequencing two
substitutions is the same as one composed substitution. -/
structure FamilyAction (S : SubstSystem.{u, v, w}) where
  /-- The statement family, indexed by contexts. -/
  Stmt : S.Ctx → Type w
  /-- The action of a substitution on a statement. -/
  act : {Γ Δ : S.Ctx} → S.Subst Γ Δ → Stmt Γ → Stmt Δ
  /-- Identity: the identity substitution fixes statements. -/
  act_var : ∀ {Γ : S.Ctx} (s : Stmt Γ), act S.var s = s
  /-- Composition: sequential action equals single action with composed
  substitution. -/
  act_comp : ∀ {Γ Δ Θ : S.Ctx} (σ : S.Subst Γ Δ) (τ : S.Subst Δ Θ)
    (s : Stmt Γ), act τ (act σ s) = act (S.compSubst τ σ) s

namespace FamilyAction

variable {S : SubstSystem.{u, v, w}} (A : FamilyAction S)

-- § 3a  Category of elements

/-- An element of a family action: a context together with a statement in that
context.  Objects of the category of elements. -/
structure Elements where
  /-- The parameter context. -/
  ctx : S.Ctx
  /-- The statement in that context. -/
  stmt : A.Stmt ctx

/-- A morphism in the category of elements: a substitution that maps one
(context, statement) pair to another.  The compatibility condition `compat`
asserts `act σ a.stmt = b.stmt`, forming a commuting square:

```text
  Stmt Γ ---act σ--→ Stmt Δ
    ↑                   ↑
  a.stmt             b.stmt
```
-/
structure Elements.Hom (a b : A.Elements) where
  /-- The underlying substitution. -/
  subst : S.Subst a.ctx b.ctx
  /-- The substitution maps the source statement to the target. -/
  compat : A.act subst a.stmt = b.stmt

/-- The identity morphism in the category of elements. -/
def Elements.Hom.idHom (a : A.Elements) : Elements.Hom A a a where
  subst := S.idSubst a.ctx
  compat := A.act_var a.stmt

/-- Composition of element morphisms. -/
def Elements.Hom.comp {a b c : A.Elements} (g : Elements.Hom A b c)
    (f : Elements.Hom A a b) : Elements.Hom A a c where
  subst := S.compSubst g.subst f.subst
  compat := by rw [← g.compat, ← f.compat, A.act_comp]

end FamilyAction

-- ============================================================================
-- § 4  Contravariant environment reindexing
-- ============================================================================

/-- **Contravariant environment reindexing**: an environment family
`Env : Ctx → Type` on which variable renamings act contravariantly.
This is a presheaf on the renaming category.

Given a renaming `ρ : Var Γ → Var Δ` (sending old names to new), `reindex ρ`
pulls an environment from `Δ` back to `Γ` by composing with `ρ`.
The laws express that this is a contravariant functor:
- `reindex id = id` (the identity renaming fixes environments),
- `reindex ρ ∘ reindex ρ' = reindex (ρ' ∘ ρ)` (composition reverses).

Concrete witness: the `close_rename` law from #9840
(`(e.rename f).close env = e.close (env ∘ f)`) shows that `Env P = P → SqlValue`
reindexes contravariantly along parameter renamings.  Similarly,
`TotalBinding n Value = Fin n → Value` from #9858 reindexes by composing
with slot renamings. -/
structure EnvContra (S : SubstSystem.{u, v, w}) where
  /-- The environment family, indexed by contexts. -/
  Env : S.Ctx → Type (max v w)
  /-- Pull back an environment along a renaming. -/
  reindex : {Γ Δ : S.Ctx} → S.Ren Γ Δ → Env Δ → Env Γ
  /-- The identity renaming fixes environments. -/
  reindex_id : ∀ {Γ : S.Ctx} (e : Env Γ), reindex _root_.id e = e
  /-- Reindexing composes contravariantly. -/
  reindex_comp : ∀ {Γ Δ Θ : S.Ctx} (ρ : S.Ren Γ Δ) (ρ' : S.Ren Δ Θ)
    (e : Env Θ), reindex ρ (reindex ρ' e) = reindex (ρ' ∘ ρ) e

namespace EnvContra

/-- **Function environments**: `Env Γ = Var Γ → α`, reindexed by
precomposition.  This is the canonical presheaf on the renaming category. -/
def fnEnv (S : SubstSystem.{u, v, w}) (α : Type w) : EnvContra S where
  Env Γ := S.Var Γ → α
  reindex ρ env := env ∘ ρ
  reindex_id _ := rfl
  reindex_comp _ _ _ := rfl

end EnvContra

-- ============================================================================
-- § 5  Canonical family action from the expression family
-- ============================================================================

/-- The expression family `S.Expr` is itself a family action: substitutions
act on expressions by `S.bind`.  The relative-monad laws of the substitution
system ARE the functoriality laws of this action. -/
def SubstSystem.exprAction (S : SubstSystem.{u, v, w}) : FamilyAction S where
  Stmt := S.Expr
  act := S.bind
  act_var := S.bind_var
  act_comp σ τ s := S.bind_assoc σ τ s

-- ============================================================================
-- § 6  Concrete instance: simple expressions over Fin n
-- ============================================================================

/-- Simple untyped arithmetic expressions over `Fin n` variables: the minimal
non-trivial substitution system.  Variables, natural number constants, and
addition. -/
inductive SimpleExpr : Nat → Type where
  /-- A variable reference. -/
  | var {n : Nat} : Fin n → SimpleExpr n
  /-- A constant natural number. -/
  | const {n : Nat} : Nat → SimpleExpr n
  /-- Addition of two expressions. -/
  | add {n : Nat} : SimpleExpr n → SimpleExpr n → SimpleExpr n

namespace SimpleExpr

/-- Apply a substitution (variable-to-expression map) to a simple
expression. -/
def substFn {m n : Nat} (σ : Fin m → SimpleExpr n) : SimpleExpr m → SimpleExpr n
  | .var x => σ x
  | .const c => .const c
  | .add e₁ e₂ => .add (e₁.substFn σ) (e₂.substFn σ)

theorem substFn_var {n : Nat} (e : SimpleExpr n) : e.substFn SimpleExpr.var = e := by
  induction e with
  | var _ => rfl
  | const _ => rfl
  | add _ _ ih₁ ih₂ => simp only [substFn, ih₁, ih₂]

theorem substFn_at_var {m n : Nat} (σ : Fin m → SimpleExpr n) (x : Fin m) :
    (SimpleExpr.var x).substFn σ = σ x := rfl

theorem substFn_assoc {m n k : Nat} (σ : Fin m → SimpleExpr n)
    (τ : Fin n → SimpleExpr k) (e : SimpleExpr m) :
    (e.substFn σ).substFn τ = e.substFn (fun x => (σ x).substFn τ) := by
  induction e with
  | var _ => rfl
  | const _ => rfl
  | add _ _ ih₁ ih₂ => simp only [substFn, ih₁, ih₂]

end SimpleExpr

/-- The substitution system of `SimpleExpr` over `Fin n` contexts. -/
def simpleSubstSystem : SubstSystem where
  Ctx := Nat
  Var := Fin
  Expr := SimpleExpr
  var := SimpleExpr.var
  bind σ := SimpleExpr.substFn σ
  bind_var := SimpleExpr.substFn_var
  bind_at_var := SimpleExpr.substFn_at_var
  bind_assoc := SimpleExpr.substFn_assoc

/-- The expression family of `simpleSubstSystem` as a family action. -/
def simpleFamilyAction : FamilyAction simpleSubstSystem :=
  simpleSubstSystem.exprAction

/-- Function environments over `simpleSubstSystem`. -/
def simpleFnEnvContra (α : Type) : EnvContra simpleSubstSystem :=
  EnvContra.fnEnv simpleSubstSystem α

-- The closed-context and substitution-fixpoint checks for `simpleSubstSystem`
-- are in `Thms.lean`, which imports the library instances for `Fin 0`.

end Silmaril.Semantics.ParamCtx

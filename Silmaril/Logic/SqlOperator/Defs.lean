module

public import Silmaril.Logic.Institution.Morphism
-- Discrete.Basic is imported for transitive dependencies (OfNat instances
-- for concrete example types), not for Discrete itself — the model category
-- uses a direct Category.{0} instance on Interp, following the EQ pattern.
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# SQL operator signatures and the operator institution

An `SqlOpSig` parametrizes a SQL dialect by its available scalar operators,
collations and aggregate functions.  Each symbol carries a typed arity over a
fixed base-sort family.  Signature morphisms map symbols while preserving the
sort contract, yielding a category with a room functor and satisfaction condition.

## Design

**Signature.**  A signature bundles three sorted symbol families:
  * `Scalar`: deterministic scalar functions (`abs`, `length`, `+`, …), each
    with an arity (`n : ℕ`, input sorts `Fin n → BaseSorts`, result sort).
  * `Collation`: binary comparison operators, each fixing the sort of values
    compared.
  * `Aggregate`: aggregate functions (`sum`, `count`, `max`, …), each with one
    input sort and one output sort.

Sorts are drawn from a fixed `BaseSorts` type supplied by the caller (typically
SQLite affinities, or a richer type system for Postgres / DuckDB).

**Morphisms.**  A signature morphism maps each symbol to one of the same type in
the target.  The resulting category is `Category (SqlOpSig BaseSorts)`.

**Expressions and sentences.**  The resolved expression language `Expr` uses
concrete scalar symbols; variables are de Bruijn indices into an explicit sorted
context (following the EQ convention of Goguen–Burstall, App. A1, Definition 56).
Expressions translate functorially along morphisms.

Sentences are universally quantified *equations* between expressions of the
same sort, and *comparison observations* asserting that a collation comparison
yields a given ordering — both closed under Boolean connectives.  This follows
the EQ pattern (equations) extended with comparison observations for SQL's
collation-aware ordering.

Collation comparisons do not appear in expressions (they yield orderings, not
sort-typed values) — they appear in sentences as `Atomic.cmpOrd`.

Interpretations provide a carrier per sort, a (possibly-failing) function per
scalar, an ordering per collation, and a fold per aggregate.  The reduct pulls
back contravariantly.  The satisfaction condition equates evaluation under a
translated expression with evaluation in the reduct.

**Relationship to existing work.**
  * *This repo*: `Silmaril.Logic.RelationalQuery` handles the table/database level
    (which columns are visible), while this module handles the *operator vocabulary*
    (which functions and collations are available inside expressions).  The two
    compose: a full SQL institution pairs a query schema with an operator signature.
  * *Goguen–Roşu ("Institution morphisms", 2002, §6)*: works at the full-query
    level.  Our operator-level signatures are finer-grained.
  * *EQ (Goguen–Burstall, App. A1)*: single universe of operation symbols.  SQL
    needs separate families because scalars, collations and aggregates have
    different evaluation protocols (row-local, comparison, fold).

**Overloaded and fallible symbols.**  Overload resolution produces distinct resolved
symbols.  Fallibility is modelled by `Option` in the interpretation: `evalScalar` may
return `none` for cast errors, division by zero, type mismatches, etc.  This is a
*partial definedness* model: `none` means the expression does not evaluate, not that
it evaluates to SQL NULL.  SQL NULL is a carrier value with its own propagation rules;
modelling it requires an explicit three-valued carrier (follow-up).  A morphism maps
to a symbol of the same sort profile, ensuring error propagation is preserved.

**Why not all renames are morphisms.**
  * *Arbitrary renames*: a morphism preserves the sort contract.  Renaming `abs`
    (Int → Int) to `length` (Text → Int) violates the arity.
  * *Scope elimination*: dropping a symbol is a signature *inclusion* in the reverse
    direction, not a forward morphism.
  * *Grouping/collation changes*: changing the collation of a GROUP BY changes which
    rows are grouped, hence which aggregate results appear.  The collation comparison
    is baked into the signature; changing it requires a new interpretation, not a
    reduct.

## References

* Goguen & Burstall, "Institutions" (JACM 39(1), 1992).
  `goguen-burstall-1992` in `references.bib`.
* Goguen & Roşu, "Institution morphisms" (Formal Aspects 13, 2002).
  `goguen-rosu-2002-institution-morphisms` in `references.bib`.
* Mossakowski, Diaconescu & Tarlecki, "What is a logic translation?"
  (Logica Universalis 3, 2009).
  `mossakowski-diaconescu-tarlecki-2009-logic-translation` in `references.bib`.
-/

@[expose] public section

namespace Silmaril.Logic.SqlOperator

open CategoryTheory Silmaril.Logic.Institution

universe u

/-! ### Signatures -/

/-- A SQL operator signature over a fixed family of base sorts.

Each scalar has an arity `n : ℕ` and input sorts `Fin n → BaseSorts`, following
the EQ convention (Goguen–Burstall, App. A1, Definition 48).  Collations and
aggregates are indexed by the sorts they operate on. -/
structure SqlOpSig (BaseSorts : Type u) where
  /-- Scalar function symbols, indexed by arity, input sorts, and result sort. -/
  Scalar : (n : ℕ) → (Fin n → BaseSorts) → BaseSorts → Type u
  /-- Collation comparison symbols, indexed by the sort they compare. -/
  Collation : BaseSorts → Type u
  /-- Aggregate function symbols, indexed by input and output sort. -/
  Aggregate : BaseSorts → BaseSorts → Type u

variable {BaseSorts : Type u}

/-- A morphism of SQL operator signatures maps each symbol family while
preserving sort contracts exactly, following the EQ pattern (Goguen–Burstall,
App. A1, Definition 49). -/
structure SqlOpSig.Hom (S T : SqlOpSig BaseSorts) where
  /-- Map scalar symbols, preserving arity and sorts. -/
  scalar : ∀ {n w s}, S.Scalar n w s → T.Scalar n w s
  /-- Map collation symbols, preserving the compared sort. -/
  collation : ∀ {s}, S.Collation s → T.Collation s
  /-- Map aggregate symbols, preserving input and output sorts. -/
  aggregate : ∀ {si so}, S.Aggregate si so → T.Aggregate si so

namespace SqlOpSig.Hom

variable {S T U : SqlOpSig BaseSorts}

def id (S : SqlOpSig BaseSorts) : Hom S S where
  scalar := _root_.id
  collation := _root_.id
  aggregate := _root_.id

def comp (σ : Hom S T) (τ : Hom T U) : Hom S U where
  scalar f := τ.scalar (σ.scalar f)
  collation c := τ.collation (σ.collation c)
  aggregate a := τ.aggregate (σ.aggregate a)

end SqlOpSig.Hom

/-- The category of SQL operator signatures over `BaseSorts`. -/
instance (BaseSorts : Type u) : Category.{u} (SqlOpSig BaseSorts) where
  Hom := SqlOpSig.Hom
  id := SqlOpSig.Hom.id
  comp := SqlOpSig.Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! Category projection simp lemmas: `𝟙 S` and `σ ≫ τ` are defined via
`SqlOpSig.Hom.id` / `SqlOpSig.Hom.comp`, so the field projections reduce
by `rfl`.  Lean's `simp` does not unfold the `Category` instance, so these
are needed for proofs that rewrite `(𝟙 S).collation c` etc. -/

@[simp] theorem SqlOpSig.Hom.id_collation {S : SqlOpSig BaseSorts}
    {s : BaseSorts} (c : S.Collation s) :
    (𝟙 S : S ⟶ S).collation c = c := rfl

@[simp] theorem SqlOpSig.Hom.comp_collation {S T U : SqlOpSig BaseSorts}
    (σ : S ⟶ T) (τ : T ⟶ U) {s : BaseSorts} (c : S.Collation s) :
    (σ ≫ τ).collation c = τ.collation (σ.collation c) := rfl

/-! ### Expressions -/

/-- Resolved scalar expressions over a SQL operator signature and a typed
context.  Every call names a concrete scalar symbol; variables are de Bruijn
indices into an explicit sorted context (following the EQ convention of
Goguen–Burstall, App. A1, Definition 56).  Argument packs use `∀ j, Expr …`,
following the EQ convention (Goguen–Burstall, App. A1, Theorem 55).

Collation comparisons produce orderings, not sort-typed values, so they appear
as sentence atoms (`Atomic.cmpOrd`) rather than expression constructors. -/
inductive Expr (S : SqlOpSig BaseSorts) {k : ℕ} (Ctx : Fin k → BaseSorts) :
    BaseSorts → Type u where
  /-- A context variable. -/
  | var (i : Fin k) : Expr S Ctx (Ctx i)
  /-- A scalar function application. -/
  | app {n : ℕ} {w : Fin n → BaseSorts} {s : BaseSorts}
    (f : S.Scalar n w s) (args : ∀ j, Expr S Ctx (w j)) :
    Expr S Ctx s

namespace Expr

variable {S T : SqlOpSig BaseSorts} {k : ℕ} {Ctx : Fin k → BaseSorts}

/-- Translation along a signature morphism.  Variables are unchanged;
scalar symbols are mapped.

Source: Goguen–Burstall, App. A1, Definition 58 (for EQ terms). -/
def translate (σ : S ⟶ T) : {s : BaseSorts} → Expr S Ctx s → Expr T Ctx s
  | _, .var i => .var i
  | _, .app f args => .app (σ.scalar f) (fun j => (args j).translate σ)

theorem translate_id {s : BaseSorts} (e : Expr S Ctx s) :
    e.translate (𝟙 S) = e := by
  induction e with
  | var _ => rfl
  | app _ _ ih => simp only [translate]; congr 1; funext j; exact ih j

theorem translate_comp {U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U)
    {s : BaseSorts} (e : Expr S Ctx s) :
    e.translate (σ ≫ τ) = (e.translate σ).translate τ := by
  induction e with
  | var _ => rfl
  | app _ _ ih => simp only [translate]; congr 1; funext j; exact ih j

end Expr

/-! ### Interpretations -/

/-- An interpretation of a SQL operator signature: a carrier for each base sort
and a function for each symbol.

Scalar evaluation may fail (`Option`), modelling SQL NULL propagation, cast
errors, division by zero, etc.  Collation comparison is total.  Aggregate
evaluation may also fail. -/
structure Interp (S : SqlOpSig BaseSorts) where
  /-- Carrier of each base sort. -/
  carrier : BaseSorts → Type u
  /-- Scalar function evaluation.  Takes optionally-valued arguments (each
  recursive sub-expression may fail) and returns an optional result.  Most
  SQL scalars propagate `none` (NULL); the interpretation is free to do so
  with monadic `do`/`←`. -/
  evalScalar : ∀ {n : ℕ} {w : Fin n → BaseSorts} {s : BaseSorts},
    S.Scalar n w s → (∀ j : Fin n, Option (carrier (w j))) → Option (carrier s)
  /-- Collation comparison (total). -/
  evalCollation : ∀ {s : BaseSorts},
    S.Collation s → carrier s → carrier s → Ordering
  /-- Aggregate evaluation over a list of input values (may fail). -/
  evalAggregate : ∀ {si so : BaseSorts},
    S.Aggregate si so → List (carrier si) → Option (carrier so)

variable {S T : SqlOpSig BaseSorts} {k : ℕ} {Ctx : Fin k → BaseSorts}

/-- The reduct of an interpretation along a signature morphism `σ : S ⟶ T`.
Contravariant: a `T`-interpretation restricts to an `S`-interpretation by
composing with the symbol maps.

Source: Goguen–Burstall, Definition 54 (for EQ). -/
def Interp.reduct (σ : S ⟶ T) (M : Interp T) : Interp S where
  carrier := M.carrier
  evalScalar f args := M.evalScalar (σ.scalar f) args
  evalCollation c := M.evalCollation (σ.collation c)
  evalAggregate a := M.evalAggregate (σ.aggregate a)

@[simp] theorem Interp.reduct_carrier (σ : S ⟶ T) (M : Interp T) :
    (M.reduct σ).carrier = M.carrier := rfl

@[simp] theorem Interp.reduct_evalScalar (σ : S ⟶ T) (M : Interp T)
    {n : ℕ} {w : Fin n → BaseSorts} {s : BaseSorts}
    (f : S.Scalar n w s) (args : ∀ j : Fin n, Option (M.carrier (w j))) :
    (M.reduct σ).evalScalar f args = M.evalScalar (σ.scalar f) args := rfl

@[simp] theorem Interp.reduct_evalCollation (σ : S ⟶ T) (M : Interp T)
    {s} (c : S.Collation s) (x y : M.carrier s) :
    (M.reduct σ).evalCollation c x y = M.evalCollation (σ.collation c) x y := rfl

@[simp] theorem Interp.reduct_id (M : Interp S) :
    M.reduct (𝟙 S) = M := rfl

theorem Interp.reduct_comp {U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U)
    (M : Interp U) : M.reduct (σ ≫ τ) = (M.reduct τ).reduct σ := rfl

/-- Interpretations form a discrete category: the only morphisms are
equalities, with no non-trivial model homomorphisms.  This follows the EQ
pattern (`Category.{0} (Algebra Sg)` in `Equational.lean`) rather than
wrapping in `Discrete`, avoiding Lean's `def`-transparency issues with
`Discrete.as`/`Discrete.mk` at polymorphic universe levels. -/
instance (S : SqlOpSig BaseSorts) : Category.{0} (Interp S) where
  Hom A B := PLift (A = B)
  id _ := ⟨rfl⟩
  comp h₁ h₂ := ⟨h₁.down.trans h₂.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The reduct functor `Interp(σ) : Interp T ⥤ Interp S`.

Contravariant: a morphism `σ : S ⟶ T` induces a functor from `T`-models
to `S`-models.  `map_id` and `map_comp` are `rfl` by proof irrelevance
on the PLift equality morphisms.

Source: Goguen–Burstall, App. A1, Definition 54 (for EQ). -/
def Interp.reductFunctor (σ : S ⟶ T) : Interp T ⥤ Interp S where
  obj M := M.reduct σ
  map h := ⟨congrArg (Interp.reduct σ) h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Evaluation -/

/-- An environment binding context variables to carrier values. -/
abbrev Env (M : Interp S) {k : ℕ} (Ctx : Fin k → BaseSorts) :=
  ∀ i : Fin k, M.carrier (Ctx i)

/-- Evaluate a scalar expression in an interpretation under an environment.

Returns `none` when any sub-expression fails (NULL, cast error, division
by zero).  Each sub-expression result is passed to `evalScalar` as an
`Option`, matching the EQ convention (Goguen–Burstall, App. A1,
Definition 57) while accommodating partiality.

The interpretation's `evalScalar` decides how to handle `none` arguments
(most SQL scalars propagate them). -/
def Expr.eval (M : Interp S) (ρ : Env M Ctx) :
    {s : BaseSorts} → Expr S Ctx s → Option (M.carrier s)
  | _, .var i => some (ρ i)
  | _, .app f args => M.evalScalar f (fun j => (args j).eval M ρ)

/-- **The key evaluation lemma**: evaluation of a translated expression in `M`
equals evaluation of the original in the reduct `M.reduct σ`.

Source: Goguen–Burstall, App. A1, the lemma underlying Proposition 60. -/
theorem Expr.eval_translate (σ : S ⟶ T) (M : Interp T) (ρ : Env M Ctx)
    {s : BaseSorts} (e : Expr S Ctx s) :
    (e.translate σ).eval M ρ = e.eval (M.reduct σ) ρ := by
  induction e with
  | var _ => rfl
  | app f args ih =>
    simp only [Expr.translate, Expr.eval]
    congr 1; funext j; exact ih j

/-! ### Sentences and satisfaction -/

/-- An atomic sentence over a SQL operator signature.  Following the EQ
convention (Goguen–Burstall, App. A1, Definition 56), sentences are built
from equations and comparison observations. -/
inductive Atomic (S : SqlOpSig BaseSorts) {k : ℕ} (Ctx : Fin k → BaseSorts) where
  /-- Definite equality: both sides evaluate successfully and yield the same
  value.  Corresponds to `∀ Ctx. t₁ = t₂` in EQ (Goguen–Burstall, Definition 56).
  When either side fails (NULL/error), the atom is false.
  Source: `goguen-burstall-1992` in `references.bib`, App. A1, Definition 56. -/
  | eq {s : BaseSorts} (lhs rhs : Expr S Ctx s) : Atomic S Ctx
  /-- Collation ordering observation: "comparing `lhs` and `rhs` under
  collation `c` yields ordering `ord`".  Both sides must evaluate
  successfully.  -/
  | cmpOrd {s : BaseSorts} (c : S.Collation s) (lhs rhs : Expr S Ctx s) (ord : Ordering) :
    Atomic S Ctx

/-- Boolean closure of atomic sentences. -/
inductive Body (S : SqlOpSig BaseSorts) {k : ℕ} (Ctx : Fin k → BaseSorts) where
  | atom : Atomic S Ctx → Body S Ctx
  | true : Body S Ctx
  | false : Body S Ctx
  | not : Body S Ctx → Body S Ctx
  | and : Body S Ctx → Body S Ctx → Body S Ctx
  | or : Body S Ctx → Body S Ctx → Body S Ctx

namespace Atomic

variable {S T : SqlOpSig BaseSorts} {k : ℕ} {Ctx : Fin k → BaseSorts}

/-- Translate an atomic sentence along a signature morphism. -/
def translate (σ : S ⟶ T) : Atomic S Ctx → Atomic T Ctx
  | .eq l r => .eq (l.translate σ) (r.translate σ)
  | .cmpOrd c l r ord => .cmpOrd (σ.collation c) (l.translate σ) (r.translate σ) ord

theorem translate_id (a : Atomic S Ctx) : a.translate (𝟙 S) = a := by
  cases a with
  | eq l r => simp only [translate, Expr.translate_id]
  | cmpOrd c l r ord => simp only [translate, Expr.translate_id, SqlOpSig.Hom.id_collation]

theorem translate_comp {U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U)
    (a : Atomic S Ctx) :
    a.translate (σ ≫ τ) = (a.translate σ).translate τ := by
  cases a with
  | eq l r => simp only [translate, Expr.translate_comp]
  | cmpOrd c l r ord => simp only [translate, Expr.translate_comp, SqlOpSig.Hom.comp_collation]

/-- Whether an atomic sentence holds in an interpretation under an environment.

For equations: both sides must evaluate to `some` and yield equal values.
For comparisons: both sides must evaluate to `some` and the collation must
yield the specified ordering.

**Partial definedness, not three-valued logic.**  Failed evaluation (cast
error, division by zero, type mismatch) falsifies the atom: an expression
that does not produce a value cannot satisfy any observation.  This is a
*partial definedness* model, not SQL NULL semantics.  SQL NULL is a carrier
value with its own propagation rules (`NOT NULL = NULL`, `NULL AND FALSE =
FALSE`); modelling those requires a three-valued carrier and an explicit
`UNKNOWN` truth value at the sentence level, which this institution does
not include (follow-up). -/
def holds (M : Interp S) (ρ : Env M Ctx) : Atomic S Ctx → Prop
  | .eq l r => ∃ v, l.eval M ρ = some v ∧ r.eval M ρ = some v
  | .cmpOrd c l r ord =>
    ∃ vl vr, l.eval M ρ = some vl ∧ r.eval M ρ = some vr ∧
      M.evalCollation c vl vr = ord

theorem holds_translate (σ : S ⟶ T) (M : Interp T) (ρ : Env M Ctx)
    (a : Atomic S Ctx) :
    (a.translate σ).holds M ρ ↔ a.holds (M.reduct σ) ρ := by
  cases a with
  | eq l r =>
    simp only [translate, holds, Expr.eval_translate]; exact Iff.rfl
  | cmpOrd c l r ord =>
    simp only [translate, holds, Expr.eval_translate]; exact Iff.rfl

end Atomic

namespace Body

variable {S T : SqlOpSig BaseSorts} {k : ℕ} {Ctx : Fin k → BaseSorts}

/-- Translate the body along a signature morphism. -/
def translate (σ : S ⟶ T) : Body S Ctx → Body T Ctx
  | .atom a => .atom (a.translate σ)
  | .true => .true
  | .false => .false
  | .not φ => .not (φ.translate σ)
  | .and φ ψ => .and (φ.translate σ) (ψ.translate σ)
  | .or φ ψ => .or (φ.translate σ) (ψ.translate σ)

theorem translate_id (φ : Body S Ctx) : φ.translate (𝟙 S) = φ := by
  induction φ with
  | atom a => simp [translate, Atomic.translate_id]
  | true => rfl
  | false => rfl
  | not _ ih => simp [translate, ih]
  | and _ _ ihφ ihψ => simp [translate, ihφ, ihψ]
  | or _ _ ihφ ihψ => simp [translate, ihφ, ihψ]

theorem translate_comp {U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U)
    (φ : Body S Ctx) :
    φ.translate (σ ≫ τ) = (φ.translate σ).translate τ := by
  induction φ with
  | atom a => simp [translate, Atomic.translate_comp]
  | true => rfl
  | false => rfl
  | not _ ih => simp [translate, ih]
  | and _ _ ihφ ihψ => simp [translate, ihφ, ihψ]
  | or _ _ ihφ ihψ => simp [translate, ihφ, ihψ]

/-- Whether a body holds in an interpretation under an environment. -/
def holds (M : Interp S) (ρ : Env M Ctx) : Body S Ctx → Prop
  | .atom a => a.holds M ρ
  | .true => True
  | .false => False
  | .not φ => ¬ φ.holds M ρ
  | .and φ ψ => φ.holds M ρ ∧ ψ.holds M ρ
  | .or φ ψ => φ.holds M ρ ∨ ψ.holds M ρ

/-- **The satisfaction condition for sentence bodies.**

Source: Goguen–Burstall, Proposition 60 (for EQ). -/
theorem holds_translate (σ : S ⟶ T) (M : Interp T) (ρ : Env M Ctx)
    (φ : Body S Ctx) :
    (φ.translate σ).holds M ρ ↔ φ.holds (M.reduct σ) ρ := by
  induction φ with
  | atom a => exact Atomic.holds_translate σ M ρ a
  | true => simp [translate, holds]
  | false => simp [translate, holds]
  | not _ ih => simp only [translate, holds, ih]
  | and _ _ ihφ ihψ => simp only [translate, holds, ihφ, ihψ]
  | or _ _ ihφ ihψ => simp only [translate, holds, ihφ, ihψ]

end Body

/-- A universally quantified sentence over a SQL operator signature: "for
every assignment of `k` context variables of sorts `Ctx`, the body holds".

This existentially packages the context, since institutions need a single
sentence type per signature.  Following the EQ convention (Goguen–Burstall,
App. A1, Definition 56). -/
structure Sentence (S : SqlOpSig BaseSorts) where
  /-- The context width. -/
  k : ℕ
  /-- The context sort assignment. -/
  ctx : Fin k → BaseSorts
  /-- The sentence body. -/
  body : Body S ctx

namespace Sentence

variable {S T : SqlOpSig BaseSorts}

/-- Translate a sentence. -/
def translate (σ : S ⟶ T) (φ : Sentence S) : Sentence T :=
  ⟨φ.k, φ.ctx, φ.body.translate σ⟩

@[simp] theorem translate_id (φ : Sentence S) : φ.translate (𝟙 S) = φ := by
  simp [Sentence.translate, Body.translate_id]

theorem translate_comp {U : SqlOpSig BaseSorts} (σ : S ⟶ T) (τ : T ⟶ U)
    (φ : Sentence S) :
    φ.translate (σ ≫ τ) = (φ.translate σ).translate τ := by
  simp [Sentence.translate, Body.translate_comp]

/-- Universal satisfaction: the body holds under every environment. -/
def valid (M : Interp S) (φ : Sentence S) : Prop :=
  ∀ ρ : Env M φ.ctx, φ.body.holds M ρ

/-- **The satisfaction condition for universal sentences.** -/
theorem valid_translate (σ : S ⟶ T) (M : Interp T) (φ : Sentence S) :
    (φ.translate σ).valid M ↔ φ.valid (M.reduct σ) := by
  simp only [valid, Sentence.translate]
  constructor
  · intro h ρ; exact (Body.holds_translate σ M ρ φ.body).mp (h ρ)
  · intro h ρ; exact (Body.holds_translate σ M ρ φ.body).mpr (h ρ)

end Sentence

end Silmaril.Logic.SqlOperator

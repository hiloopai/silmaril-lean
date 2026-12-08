module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Relational Lattice of JSON Path-Query Interpreters (`Silmaril.Formats.JsonQuery.Interpreter`)

Defines the complete lattice of relational interpreters of the form
`B → Q → O → Prop` (fixed byte carrier `B`, common query type `Q`, and
observation/result type `O`), ordered pointwise by inclusion, together with:

* **Partial deterministic interpreters** `PartialInterp B Q O` (`B → Q → Option O`)
  ordered by graph extension (`f ≤ g` iff every observation of `f` is also made
  by `g`), where `none` denotes *no observation* (outside the interpreter's domain).
* **Total deterministic interpreters** `TotalInterp B Q O` (`B → Q → O`) embedded
  into `PartialInterp B Q O` and `RelInterp B Q O`.
* **Structured observations** `QueryObs V ED EQ EE` explicitly separating a
  produced JSON value (including JSON `null` as a value of `V`), an explicit
  path miss (`miss`), document decode errors (`docError`), query syntax/admission
  errors (`queryError`), and runtime/evaluation errors (`evalError`) — all of
  which are distinct from `none` (no observation) in `PartialInterp`.

The non-trivial lattice, embedding, meet, compatible-join, and conflict laws live
in `Silmaril.Formats.JsonQuery.Interpreter.Thms` (proved in
`Silmaril.Proofs.Formats.JsonQuery.Interpreter`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Interpreter

universe u v w z

/-! ## Relational interpreters and their complete lattice -/

/-- A relational interpreter from raw input bytes `B` and path queries `Q` to
observations `O`, ordered pointwise by inclusion (`R ≤ S` iff every observation
permitted by `R` is permitted by `S`). -/
def RelInterp (B : Type u) (Q : Type v) (O : Type w) : Type (max u v w) :=
  B → Q → O → Prop

namespace RelInterp

variable {B : Type u} {Q : Type v} {O : Type w}

instance : CompleteLattice (RelInterp B Q O) :=
  inferInstanceAs (CompleteLattice (B → Q → O → Prop))

theorem le_iff {R S : RelInterp B Q O} :
    R ≤ S ↔ ∀ b q o, R b q o → S b q o :=
  Iff.rfl

@[ext] theorem ext {R S : RelInterp B Q O} (h : ∀ b q o, R b q o ↔ S b q o) :
    R = S := by
  funext b q o
  exact propext (h b q o)

@[simp] theorem bot_apply (b : B) (q : Q) (o : O) :
    (⊥ : RelInterp B Q O) b q o ↔ False :=
  Iff.rfl

@[simp] theorem top_apply (b : B) (q : Q) (o : O) :
    (⊤ : RelInterp B Q O) b q o ↔ True :=
  Iff.rfl

@[simp] theorem inf_apply (R S : RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (R ⊓ S) b q o ↔ R b q o ∧ S b q o :=
  Iff.rfl

@[simp] theorem sup_apply (R S : RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (R ⊔ S) b q o ↔ R b q o ∨ S b q o :=
  Iff.rfl

/-- A relational interpreter is **functional** (deterministic) when each byte input
and query pair `(b, q)` yields at most one observation `o`. -/
def Functional (R : RelInterp B Q O) : Prop :=
  ∀ b q o₁ o₂, R b q o₁ → R b q o₂ → o₁ = o₂

/-- A relational interpreter is **total** when every `(b, q)` has at least one
observation `o`. -/
def Total (R : RelInterp B Q O) : Prop :=
  ∀ b q, ∃ o, R b q o

/-- Two relational interpreters are **compatible** when they never assign distinct
observations to the same `(b, q)`. -/
def Compatible (R S : RelInterp B Q O) : Prop :=
  ∀ b q o₁ o₂, R b q o₁ → S b q o₂ → o₁ = o₂

end RelInterp

/-! ## Partial deterministic interpreters (`B → Q → Option O`) -/

/-- Graph-extension order on partial functions `B → Q → Option O`: `Extends f g`
holds iff every observation produced by `f` is also produced by `g`. -/
def Extends {B : Type u} {Q : Type v} {O : Type w} (f g : B → Q → Option O) : Prop :=
  ∀ b q o, f b q = some o → g b q = some o

/-- Deterministic partial interpreters `B → Q → Option O`, ordered by graph
extension (`f ≤ g ↔ Extends f.run g.run`).
`none` denotes *no observation* (outside the interpreter's domain). -/
def PartialInterp (B : Type u) (Q : Type v) (O : Type w) : Type (max u v w) :=
  B → Q → Option O

namespace PartialInterp

variable {B : Type u} {Q : Type v} {O : Type w}

/-- View a partial function `B → Q → Option O` as a `PartialInterp`. -/
def of (f : B → Q → Option O) : PartialInterp B Q O := f

/-- Extract the underlying partial function `B → Q → Option O`. -/
def run (f : PartialInterp B Q O) : B → Q → Option O := f

@[simp] theorem run_of (f : B → Q → Option O) : (of f).run = f := rfl
@[simp] theorem of_run (f : PartialInterp B Q O) : of f.run = f := rfl

@[ext] theorem ext {f g : PartialInterp B Q O} (h : ∀ b q, f.run b q = g.run b q) :
    f = g := by
  funext b q
  exact h b q

instance : PartialOrder (PartialInterp B Q O) where
  le f g := Extends f.run g.run
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁ h₂ b q o h := h₂ b q o (h₁ b q o h)
  le_antisymm f g h₁ h₂ := by
    apply PartialInterp.ext
    intro b q
    cases hf : f.run b q with
    | some o => exact (h₁ b q o hf).symm
    | none =>
      cases hg : g.run b q with
      | none => rfl
      | some o => exact absurd (h₂ b q o hg) (by simp [hf])

theorem le_iff {f g : PartialInterp B Q O} : f ≤ g ↔ Extends f.run g.run :=
  Iff.rfl

theorem of_le_of {f g : B → Q → Option O} : of f ≤ of g ↔ Extends f g :=
  Iff.rfl

/-- The everywhere-undefined partial interpreter (no observations): least element. -/
instance : OrderBot (PartialInterp B Q O) where
  bot := of fun _ _ => none
  bot_le _ _ _ _ h := by simp [run, of] at h

@[simp] theorem run_bot (b : B) (q : Q) : (⊥ : PartialInterp B Q O).run b q = none := rfl

/-- Graph embedding of a partial deterministic interpreter into `RelInterp B Q O`:
`f.graph b q o ↔ f.run b q = some o`. -/
def graph (f : PartialInterp B Q O) : RelInterp B Q O :=
  fun b q o => f.run b q = some o

@[simp] theorem graph_apply (f : PartialInterp B Q O) (b : B) (q : Q) (o : O) :
    f.graph b q o ↔ f.run b q = some o :=
  Iff.rfl

/-- The domain of `(b, q)` pairs on which `f` produces an observation. -/
def dom (f : PartialInterp B Q O) : Set (B × Q) :=
  {p | (f.run p.1 p.2).isSome}

/-- A partial interpreter is total when it produces an observation on every `(b, q)`. -/
def IsTotal (f : PartialInterp B Q O) : Prop :=
  ∀ b q, (f.run b q).isSome

/-- Two partial interpreters are compatible when they agree wherever both are defined. -/
def Compatible (f g : PartialInterp B Q O) : Prop :=
  ∀ b q o₁ o₂, f.run b q = some o₁ → g.run b q = some o₂ → o₁ = o₂

/-- A family of partial interpreters is pairwise compatible when any two members agree
wherever both are defined. -/
def PairwiseCompatible (S : Set (PartialInterp B Q O)) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, Compatible f g

/-- Computable binary meet of partial interpreters (requires `[DecidableEq O]`):
keeps observations on which `f` and `g` agree and returns `none` otherwise. -/
def meet [DecidableEq O] (f g : PartialInterp B Q O) : PartialInterp B Q O :=
  of fun b q =>
    match f.run b q, g.run b q with
    | some o₁, some o₂ => if o₁ = o₂ then some o₁ else none
    | _, _ => none

/-- Classical binary meet of partial interpreters (without `[DecidableEq O]`):
keeps observations on which `f` and `g` agree and returns `none` otherwise. -/
noncomputable def meetClassical (f g : PartialInterp B Q O) : PartialInterp B Q O :=
  open Classical in
  of fun b q =>
    match f.run b q, g.run b q with
    | some o₁, some o₂ => if o₁ = o₂ then some o₁ else none
    | _, _ => none

/-- Left-biased union of two partial interpreters: returns `f.run b q` if defined,
otherwise `g.run b q`. When `f` and `g` are `Compatible`, this is their exact least
upper bound. -/
def orElse (f g : PartialInterp B Q O) : PartialInterp B Q O :=
  of fun b q =>
    match f.run b q with
    | some o => some o
    | none => g.run b q

/-- Restrict a partial interpreter to inputs satisfying predicate `P`. -/
noncomputable def restrict (f : PartialInterp B Q O) (P : B → Q → Prop) :
    PartialInterp B Q O :=
  open Classical in
  of fun b q => if P b q then f.run b q else none

/-- Recover a partial interpreter from a (functional) relational interpreter. -/
noncomputable def ofFunctional (R : RelInterp B Q O) : PartialInterp B Q O :=
  open Classical in
  of fun b q => if h : ∃ o, R b q o then some h.choose else none

/-- Greatest lower bound of a nonempty set of partial interpreters, via the
relational `sInf` of their graphs. -/
noncomputable def sInfPartial (S : Set (PartialInterp B Q O)) : PartialInterp B Q O :=
  ofFunctional (sInf (graph '' S))

/-- Least upper bound of a pairwise-compatible set of partial interpreters, via
the relational `sSup` of their graphs. -/
noncomputable def sSupPartial (S : Set (PartialInterp B Q O)) : PartialInterp B Q O :=
  ofFunctional (sSup (graph '' S))

end PartialInterp

/-! ## Total deterministic interpreters (`B → Q → O`) -/

/-- Deterministic total interpreters `B → Q → O`. -/
def TotalInterp (B : Type u) (Q : Type v) (O : Type w) : Type (max u v w) :=
  B → Q → O

namespace TotalInterp

variable {B : Type u} {Q : Type v} {O : Type w}

/-- View a total function `B → Q → O` as a `TotalInterp`. -/
def of (f : B → Q → O) : TotalInterp B Q O := f

/-- Extract the underlying total function `B → Q → O`. -/
def run (f : TotalInterp B Q O) : B → Q → O := f

@[simp] theorem run_of (f : B → Q → O) : (of f).run = f := rfl
@[simp] theorem of_run (f : TotalInterp B Q O) : of f.run = f := rfl

@[ext] theorem ext {f g : TotalInterp B Q O} (h : ∀ b q, f.run b q = g.run b q) :
    f = g := by
  funext b q
  exact h b q

/-- Embed a total interpreter into `PartialInterp B Q O` by wrapping every output in `some`. -/
def toPartial (f : TotalInterp B Q O) : PartialInterp B Q O :=
  PartialInterp.of fun b q => some (f.run b q)

@[simp] theorem run_toPartial (f : TotalInterp B Q O) (b : B) (q : Q) :
    f.toPartial.run b q = some (f.run b q) :=
  rfl

/-- Graph embedding of a total deterministic interpreter into `RelInterp B Q O`:
`f.graph b q o ↔ f.run b q = o`. -/
def graph (f : TotalInterp B Q O) : RelInterp B Q O :=
  fun b q o => f.run b q = o

@[simp] theorem graph_apply (f : TotalInterp B Q O) (b : B) (q : Q) (o : O) :
    f.graph b q o ↔ f.run b q = o :=
  Iff.rfl

end TotalInterp

/-! ## Structured observation type `QueryObs` -/

/-- Structured observation/result of a JSON path-query interpreter, explicitly
separating:
* `value v` — a JSON value was produced (including JSON `null` as a value of `V`),
* `miss` — the document and query were valid, and the path cleanly matched no target,
* `docError err` — raw input bytes failed document decoding,
* `queryError err` — the query was malformed or rejected by the query profile,
* `evalError err` — a runtime/evaluation error occurred (e.g. duplicate key or type error).

Inside `PartialInterp B Q (QueryObs V ED EQ EE)`, `none` represents *no observation*
(the interpreter is undefined on `(b, q)`), which is strictly distinct from every
`some (o : QueryObs V ED EQ EE)` constructor. -/
inductive QueryObs (V : Type u) (ED : Type v) (EQ : Type w) (EE : Type z) where
  | value (v : V)
  | miss
  | docError (err : ED)
  | queryError (err : EQ)
  | evalError (err : EE)
  deriving DecidableEq, Repr

namespace QueryObs

variable {V : Type u} {ED : Type v} {EQ : Type w} {EE : Type z}

theorem some_value_ne_none (v : V) :
    (some (QueryObs.value v) : Option (QueryObs V ED EQ EE)) ≠ none :=
  Option.some_ne_none _

theorem some_miss_ne_none :
    (some QueryObs.miss : Option (QueryObs V ED EQ EE)) ≠ none :=
  Option.some_ne_none _

theorem some_docError_ne_none (e : ED) :
    (some (QueryObs.docError e) : Option (QueryObs V ED EQ EE)) ≠ none :=
  Option.some_ne_none _

theorem some_queryError_ne_none (e : EQ) :
    (some (QueryObs.queryError e) : Option (QueryObs V ED EQ EE)) ≠ none :=
  Option.some_ne_none _

theorem some_evalError_ne_none (e : EE) :
    (some (QueryObs.evalError e) : Option (QueryObs V ED EQ EE)) ≠ none :=
  Option.some_ne_none _

theorem value_ne_miss (v : V) :
    (QueryObs.value v : QueryObs V ED EQ EE) ≠ QueryObs.miss := by
  intro h; cases h

theorem value_ne_docError (v : V) (e : ED) :
    (QueryObs.value v : QueryObs V ED EQ EE) ≠ QueryObs.docError e := by
  intro h; cases h

theorem value_ne_queryError (v : V) (e : EQ) :
    (QueryObs.value v : QueryObs V ED EQ EE) ≠ QueryObs.queryError e := by
  intro h; cases h

theorem value_ne_evalError (v : V) (e : EE) :
    (QueryObs.value v : QueryObs V ED EQ EE) ≠ QueryObs.evalError e := by
  intro h; cases h

theorem miss_ne_docError (e : ED) :
    (QueryObs.miss : QueryObs V ED EQ EE) ≠ QueryObs.docError e := by
  intro h; cases h

theorem miss_ne_queryError (e : EQ) :
    (QueryObs.miss : QueryObs V ED EQ EE) ≠ QueryObs.queryError e := by
  intro h; cases h

theorem miss_ne_evalError (e : EE) :
    (QueryObs.miss : QueryObs V ED EQ EE) ≠ QueryObs.evalError e := by
  intro h; cases h

theorem docError_ne_queryError (ed : ED) (eq : EQ) :
    (QueryObs.docError ed : QueryObs V ED EQ EE) ≠ QueryObs.queryError eq := by
  intro h; cases h

theorem docError_ne_evalError (ed : ED) (ee : EE) :
    (QueryObs.docError ed : QueryObs V ED EQ EE) ≠ QueryObs.evalError ee := by
  intro h; cases h

theorem queryError_ne_evalError (eq : EQ) (ee : EE) :
    (QueryObs.queryError eq : QueryObs V ED EQ EE) ≠ QueryObs.evalError ee := by
  intro h; cases h

end QueryObs

end Silmaril.Formats.JsonQuery.Interpreter

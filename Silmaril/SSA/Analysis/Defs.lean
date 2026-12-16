module

/-! # Indexed forward analyses

A flow belongs to the semantics. A producer supplies only the assignment.
Distinct edges may have the same endpoints but different effects or replies.
-/

@[expose] public section

namespace Silmaril.SSA.Analysis

/-- An IR adapter fixes the initial states and the full concrete step relation.
The state type can change at every program point. -/
structure Flow (P : Type) where
  State : P → Type
  start : P
  entry : State start → Prop
  Edge : Type
  src : Edge → P
  dst : Edge → P
  step : (e : Edge) → State (src e) → State (dst e) → Prop

variable {P : Type}

/-- Endpoints of arbitrary finite execution prefixes, including length zero. -/
inductive Reachable (F : Flow P) : (p : P) → F.State p → Prop where
  | start {s} : F.entry s → Reachable F F.start s
  | next (e : F.Edge) {s t} :
      Reachable F (F.src e) s → F.step e s t → Reachable F (F.dst e) t

abbrev Predicate (F : Flow P) := (p : P) → F.State p → Prop

/-- Semantic obligations. Direct proofs can bypass abstract order and transfer. -/
structure Checked (F : Flow P) (I : Predicate F) : Prop where
  entry : ∀ {s}, F.entry s → I F.start s
  edge : ∀ (e : F.Edge) {s t}, I (F.src e) s → F.step e s t → I (F.dst e) t

/-- A plug-in defines inclusion and concretization without any proof obligations. -/
class Domain (S A : P → Type) where
  le : (p : P) → A p → A p → Prop
  holds : (p : P) → A p → S p → Prop

variable {S A : P → Type}

/-- The only order law needed by the checker. Smaller facts describe fewer states. -/
class OrderSound (S A : P → Type) [Domain S A] : Prop where
  weaken : ∀ {p} {a b : A p} {s : S p},
    Domain.le (S := S) p a b → Domain.holds p a s → Domain.holds p b s

/-- Optional operation for producers. A proposed join is checked at each incoming edge. -/
class Merge (A : P → Type) where
  join : (p : P) → A p → A p → A p

abbrev Assignment (A : P → Type) := (p : P) → A p

/-- Interpret a producer's assignment pointwise. -/
def meaning (F : Flow P) [Domain F.State A] (x : Assignment A) : Predicate F :=
  fun p s => Domain.holds p (x p) s

/-- An abstract seed and one transformer per semantic edge. -/
structure Transfer (F : Flow P) (A : P → Type) where
  seed : A F.start
  next : (e : F.Edge) → A (F.src e) → A (F.dst e)

variable {F : Flow P} [Domain F.State A]

/-- Reusable evidence for the transformers, independent of the producer. -/
structure Transfer.Sound (T : Transfer F A) : Prop where
  seed : ∀ {s}, F.entry s → Domain.holds F.start T.seed s
  next : ∀ (e : F.Edge) (a : A (F.src e)) {s t},
    Domain.holds (F.src e) a s → F.step e s t → Domain.holds (F.dst e) (T.next e a) t

/-- The target must include the entire abstract post-state of this edge. -/
def Transfer.accepts (T : Transfer F A) (x : Assignment A) (e : F.Edge) : Prop :=
  Domain.le (S := F.State) (F.dst e) (T.next e (x (F.src e))) (x (F.dst e))

/-- The post-fixed-point obligations include the seed even if entry has predecessors. -/
structure Postfixed (T : Transfer F A) (x : Assignment A) : Prop where
  entry : Domain.le (S := F.State) F.start T.seed (x F.start)
  edge : ∀ e, T.accepts x e

/-- A finite enumeration must cover the semantic edge type. Duplicates are harmless. -/
structure Edges (F : Flow P) where
  all : List F.Edge
  complete : ∀ e, e ∈ all

variable [∀ p, DecidableRel (Domain.le (S := F.State) (A := A) p)]

instance (T : Transfer F A) (x : Assignment A) (e : F.Edge) : Decidable (T.accepts x e) :=
  inferInstanceAs (Decidable (Domain.le (S := F.State) _ _ _))

/-- Validate arbitrary producer output on a finite flow with decidable inclusion. -/
def check (es : Edges F) (T : Transfer F A) (x : Assignment A) : Bool :=
  decide (Domain.le (S := F.State) F.start T.seed (x F.start) ∧
    ∀ e ∈ es.all, T.accepts x e)

end Silmaril.SSA.Analysis

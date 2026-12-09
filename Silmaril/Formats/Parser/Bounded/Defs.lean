module

public import Silmaril.Formats.Parser.Lattice.Defs

@[expose] public section

/-!
# Bounded parser families

A small, format-independent contract for parsers that run at an indexed bound.
A run succeeds, certifies rejection, reports an unsupported construct, or stops
before the bound suffices.  Only the first two verdicts carry semantic
evidence: `unsupported` and `outOfBudget` say nothing about the intended
relation.

The index is just a type.  Support growth (`SupportMonotone`, `OrderedFamily`)
needs a preorder; precision between two levels (`Precise`), determinism and
exhaustion (`Exhaustive`) do not.  Exhaustion is never assumed: every theorem
that identifies the union of supports with the intended relation takes it as a
hypothesis.

This module is the verdict/refinement core.  It is AST-level and
proof-irrelevant: a level's support is the relation of its successful runs.
The witness-carrying view, which reuses `BoundedSpan` and `ExactSpan` from
`Silmaril.Formats.Parser.Refinement.Defs`, is in
`Silmaril.Formats.Parser.Bounded.Span.Defs`.  Format instances live in
example modules and are not imported here.
-/

namespace Silmaril.Formats.Parser.Bounded

open Silmaril.Formats.Parser

universe u v w

variable {S : Type u} {I : Type v} {A : Type w}

/-- The observable verdict of one bounded parser run. -/
inductive Outcome (A : Type w) where
  | success (value : A)
  | rejected
  | unsupported
  | outOfBudget
  deriving Repr, DecidableEq

namespace Outcome

/-- The relational support of successful runs. -/
def successRel (run : S → Outcome A) : ParseAST S A :=
  fun s a => run s = .success a

end Outcome

/-- A bounded parser family with one shared intended relation. -/
structure Family (S : Type u) (I : Type v) (A : Type w) where
  /-- The executable at a level. -/
  run : I → S → Outcome A
  /-- The relation all levels approximate. -/
  intended : ParseAST S A
  /-- Every reported success is in the intended relation. -/
  sound : ∀ i s a, run i s = .success a → intended s a
  /-- A certified rejection has no intended parse. -/
  certifiedReject : ∀ i s, run i s = .rejected → ∀ a, ¬ intended s a

namespace Family

variable (F : Family S I A)

/-- The fixed-endpoint lattice object exposed by one level. -/
def support (i : I) : FixedAST S A :=
  FixedAST.of (Outcome.successRel (F.run i))

/-- Pointwise refinement between families with the same endpoints and levels. -/
def Refines (G : Family S I A) : Prop :=
  ∀ i s a, F.run i s = .success a → G.run i s = .success a

/-- Level `j` keeps every successful AST of level `i`. -/
def Precise (i j : I) : Prop :=
  ∀ s a, F.run i s = .success a → F.run j s = .success a

/-- Each level returns at most one successful AST per input. -/
def Deterministic : Prop :=
  ∀ i s a b, F.run i s = .success a → F.run i s = .success b → a = b

/-- Support growth along an ordered index.  It is optional. -/
def SupportMonotone [LE I] : Prop :=
  ∀ ⦃i j⦄, i ≤ j → F.support i ≤ F.support j

/-- The explicit exhaustion hypothesis: every intended pair is found at some level.
Nothing in this library assumes it; theorems that need it take it as an argument. -/
def Exhaustive : Prop :=
  ∀ s a, F.intended s a → ∃ i, F.run i s = .success a

/-- Add a level, indexed by `none`, with the same intended relation and contracts. -/
def addLevel (runNew : S → Outcome A)
    (soundNew : ∀ s a, runNew s = .success a → F.intended s a)
    (rejectNew : ∀ s, runNew s = .rejected → ∀ a, ¬ F.intended s a) :
    Family S (Option I) A where
  run i := match i with
    | none => runNew
    | some j => F.run j
  intended := F.intended
  sound i s a h := match i with
    | none => soundNew s a h
    | some j => F.sound j s a h
  certifiedReject i s h := match i with
    | none => rejectNew s h
    | some j => F.certifiedReject j s h

end Family

/-- A family whose support grows along a preordered index. -/
structure OrderedFamily (S : Type u) (I : Type v) (A : Type w) [Preorder I]
    extends Family S I A where
  support_mono : toFamily.SupportMonotone

end Silmaril.Formats.Parser.Bounded

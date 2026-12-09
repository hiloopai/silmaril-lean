module

public import Silmaril.Logic.SetTheory.Inductive.Semantics
public import Silmaril.Logic.SetTheory.Nat

@[expose] public section

/-!
# Bounded traces as scoped membership formulas

A local transition relation is a scoped formula `R : Formula (n + 2)` whose index `1` is the
current state, index `0` the next state, and whose remaining indices are parameters. A target is
a formula `F : Formula (n + 1)` about the state at index `0`. `reach R F k` is the actual
membership formula, with nested existential binders, stating that the state at index `0` reaches
a state satisfying `F` in exactly `k` steps of `R`. Its Tarski meaning in every membership
structure is `Run`, a finite run indexed by the natural numbers up to `k` (see `Trace.Thms`).

The length `k` is a metalevel parameter: the formula is a finite unfolding with one binder per
step, not an internal finite sequence object. A single sentence quantifying over all lengths
needs an internal coding of finite sequences, which this file does not provide.
-/

namespace Silmaril.Logic.SetTheory.Inductive.Trace

universe u

open Formula

/-- Re-scope a formula about the state at index `0` under one extra binder at index `1`. -/
def shiftState {n : Nat} (p : Formula (n + 1)) : Formula (n + 2) :=
  p.subst (Formula.lift Fin.succ)

/-- The state at index `0` reaches a state satisfying `F` in exactly `k` steps of `R`. -/
def reach {n : Nat} (R : Formula (n + 2)) (F : Formula (n + 1)) : Nat → Formula (n + 1)
  | 0 => F
  | k + 1 => .ex (.conj R (shiftState (reach R F k)))

/-- The closed sentence: some state satisfying `I` reaches `F` in exactly `k` steps of `R`. -/
def sentence (I : Formula 1) (R : Formula 2) (F : Formula 1) (k : Nat) : Sentence :=
  .ex (.conj I (reach R F k))

/-- The semantic step relation denoted by `R` under the parameters `E`. -/
def Step {M : Type u} [Membership M M] {n : Nat} (R : Formula (n + 2)) (E : Fin n → M)
    (a b : M) : Prop :=
  R.eval (Fin.cons b (Fin.cons a E))

/-- The semantic state predicate denoted by `F` under the parameters `E`. -/
def Holds {M : Type u} [Membership M M] {n : Nat} (F : Formula (n + 1)) (E : Fin n → M)
    (a : M) : Prop :=
  F.eval (Fin.cons a E)

/-- A run of length `k` from `x` along `step`, ending in `final`. -/
def Run {M : Type u} (step : M → M → Prop) (final : M → Prop) (k : Nat) (x : M) : Prop :=
  ∃ t : Nat → M, t 0 = x ∧ (∀ i < k, step (t i) (t (i + 1))) ∧ final (t k)

/-! ## A concrete local transition: the von Neumann successor -/

/-- `x0 = ∅`, about the state at index `0`. -/
def isEmpty {n : Nat} : Formula (n + 1) := .all (.neg (.mem 0 1))

/-- `x0 = x1 ∪ {x1}`: index `0` is the successor of index `1`. -/
def isSucc {n : Nat} : Formula (n + 2) := .all (.iff (.mem 0 1) (.disj (.mem 0 2) (.eq 0 2)))

/-- The closed successor-trace sentence: starting at `∅`, `k` successor steps reach `F`. -/
def succSentence (F : Formula 1) (k : Nat) : Sentence := sentence isEmpty isSucc F k

end Silmaril.Logic.SetTheory.Inductive.Trace

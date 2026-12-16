module

public import Silmaril.SSA.AssertionSigma.Lifting.Thms
public import Silmaril.SSA.AssertionSigma.Reachability.Thms

/-! # Presheaf observations and their external order (*SSA v2*, `lab-sigma.md` §§2–4) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B : PSh C}

/-- Generalized elements, retaining the stage. -/
abbrev Points (A : PSh C) := Σ i, A.obj (op i)

/-- An open predicate, read at each generalized element. -/
def holds (q : D.Map A (one C)) : Set (Points A) := {p | PUnit.unit ∈ q.val p.1 p.2}

/-- Observable predicates. These correspond to maps to the subobject of truth values. -/
def tests (D : Dominance C) (A : PSh C) : Tests (Points A) :=
  Set.range (holds (D := D) (A := A))

/-- A partial map has at most one outcome at the current stage. -/
def outcomes (p : D.Map A B) (x : Points A) : Set (Points B) := Sigma.mk x.1 '' p.val x.1 x.2

/-- Closure sufficient for countable iteration. Top and finite meets follow from dominance. -/
class HasIteration (D : Dominance C) : Prop where
  empty (i : C) : D.Open (⊥ : Sieve i)
  chain {i : C} (s : ℕ → Sieve i) : Monotone s → (∀ n, D.Open (s n)) → D.Open (⨆ n, s n)

instance : HasIteration (all C) := ⟨fun _ => trivial, fun _ _ _ => trivial⟩

end Silmaril.SSA.AssertionSigma.Dominance

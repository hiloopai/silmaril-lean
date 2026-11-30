module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Silmaril.Logic.Institution.Examples.FirstOrder

@[expose] public section

/-!
# Sorted equality arrangements

An arrangement records an equivalence relation on the context variables of each sort.
A true entry specifies equality, and a false entry specifies disequality.
-/

namespace Silmaril.Logic.Smt.NelsonOppen

universe u v w

variable {S : Type u} {k : Nat}

/-- The variables of sort `s` in the shared context. -/
abbrev Fiber (Γ : Fin k → S) (s : S) := {i : Fin k // Γ i = s}

namespace Arrangement

/-- A matrix entry is indexed by a pair of variables of the same sort. -/
abbrev Pair (Γ : Fin k → S) := {p : Fin k × Fin k // Γ p.1 = Γ p.2}

/-- One equality bit for each ordered pair of same-sort variables. -/
abbrev Matrix (Γ : Fin k → S) := Pair Γ → Bool

variable {Γ : Fin k → S}

/-- Read the equality bit on a sort fiber. -/
def Matrix.equal (m : Matrix Γ) {s : S} (i j : Fiber Γ s) : Bool :=
  m ⟨(i.val, j.val), i.property.trans j.property.symm⟩

/-- The matrix gives an equivalence relation on each sort fiber. The tests range over
context variables and their fibers, which also allows enumeration with infinitely many sorts. -/
def Matrix.Valid (m : Matrix Γ) : Prop :=
  (∀ i : Fin k, m ⟨(i, i), rfl⟩ = true) ∧
  (∀ p : Pair Γ, m p = m ⟨(p.val.2, p.val.1), p.property.symm⟩) ∧
  (∀ (i : Fin k) (j l : Fiber Γ (Γ i)),
    m ⟨(i, j.val), j.property.symm⟩ = true →
    m.equal j l = true →
    m ⟨(i, l.val), l.property.symm⟩ = true)

/-- Validity is decidable by testing the finite domain of each quantified condition. -/
instance [DecidableEq S] (m : Matrix Γ) : Decidable m.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Arrangement

/-- A complete, consistent choice of equality or disequality on each sort fiber. -/
abbrev Arrangement (Γ : Fin k → S) := {m : Arrangement.Matrix Γ // m.Valid}

/-- Evaluate a context variable viewed as a member of a sort fiber. -/
def fiberValue {Γ : Fin k → S} {A : S → Type v} (ρ : ∀ i, A (Γ i))
    {s : S} (i : Fiber Γ s) : A s :=
  i.property ▸ ρ i.val

namespace Arrangement

variable {Γ : Fin k → S} {A : S → Type v}

/-- Enumerate all Boolean matrices and keep those satisfying the equivalence laws.
This is exhaustive search over one bit per ordered same-sort pair. The sort type itself need
only have decidable equality. -/
def enumerate (Γ : Fin k → S) [DecidableEq S] : Finset (Arrangement Γ) :=
  (Subtype.fintype (Matrix.Valid (Γ := Γ))).elems

/-- The candidate matrix obtained by comparing the values of each sorted pair. -/
def Matrix.ofAssignment (ρ : ∀ i, A (Γ i)) [∀ s, DecidableEq (A s)] : Matrix Γ :=
  fun p => decide
    (fiberValue ρ ⟨p.val.1, p.property⟩ = fiberValue ρ ⟨p.val.2, rfl⟩)

/-- The equality bit of an arrangement on a sort fiber. -/
def equal (a : Arrangement Γ) {s : S} (i j : Fiber Γ s) : Bool :=
  Matrix.equal a.val i j

/-- An assignment realizes an arrangement when its equality pattern agrees on every fiber. -/
def Realizes (a : Arrangement Γ) (ρ : ∀ i, A (Γ i)) : Prop :=
  ∀ (s : S) (i j : Fiber Γ s), a.equal i j = true ↔ fiberValue ρ i = fiberValue ρ j

/-- Two assignments have the same equality pattern on each sort fiber. -/
def SamePattern {B : S → Type w} (ρ : ∀ i, A (Γ i)) (σ : ∀ i, B (Γ i)) : Prop :=
  ∀ (s : S) (i j : Fiber Γ s), fiberValue ρ i = fiberValue ρ j ↔
    fiberValue σ i = fiberValue σ j

open Silmaril.Logic.Institution.Examples

variable {Sg : FOL.Signature} {Δ : Fin k → Sg.S}

/-- The FOL term for a variable in a sort fiber. -/
def fiberTerm {s : Sg.S} (i : Fiber Δ s) : EQ.Term Sg.toSignature Δ s :=
  i.property ▸ .var i.val

/-- The positive or negative FOL equality literal picked by the arrangement. -/
def literal (a : Arrangement Δ) {s : Sg.S} (i j : Fiber Δ s) : FOL.Formula Sg Δ :=
  let eq := FOL.Formula.eq (fiberTerm i) (fiberTerm j)
  if a.equal i j then eq else .not eq

/-- The same-sort pairs in context index order. -/
def pairs (Γ : Fin k → S) [DecidableEq S] : List (Pair Γ) :=
  (List.finRange k).flatMap fun i =>
    (List.finRange k).filterMap fun j =>
      if h : Γ i = Γ j then some ⟨(i, j), h⟩ else none

/-- The conjunction of all arrangement literals, with `true` as the empty conjunction. -/
def formula (a : Arrangement Δ) [DecidableEq Sg.S] : FOL.Formula Sg Δ :=
  (pairs Δ).foldr
    (fun p tail => .and (a.literal ⟨p.val.1, p.property⟩ ⟨p.val.2, rfl⟩) tail) .tt

end Arrangement

end Silmaril.Logic.Smt.NelsonOppen

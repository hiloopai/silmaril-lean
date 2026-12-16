module

public import Silmaril.SSA.RecordSaturation.Heap.Defs

/-!
# Returning heap programs in the refined SSA calculus

New results for [Neel Krishnaswami's *ssa-v2*](../../../NOTICES/KrishnaswamiSSA/README.md),
base §4.11 and theory §1.9.
-/

@[expose] public section
namespace SSA.ReturningRecords

open Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}

/-- All four real heap instructions, with arbitrary control flow and nested fixes. -/
abbrev HeapProgram {p : sig.CTy} (u : LTm sig Γ l p) :=
  fragment True (fun f => f ≠ SEOp.ch) u

/-- At each enabled environment and entry, one admitted heap has a returning run. -/
def ReturnsOn (t : Lbl sig Γ l k) (M : LTyR (model N) Γ k) : Prop :=
  ∀ γ x, (M.at γ x).Nonempty →
    ∃ w ∈ M.at γ x, ∃ B y q, (model N).M.Exits ((realize (model N) t).den γ x) w B y q

/-- The same test for a region. -/
def ReturnsFrom (r : Reg sig Γ l) (P : Assn (model N) Γ) : Prop :=
  ∀ γ, (P.sat γ).Nonempty →
    ∃ w ∈ P.sat γ, ∃ B y q, (model N).M.Exits ((realize (model N) r).den γ) w B y q

/-- Expose the sum tags of a value up to pure βη. Base values and units are unrestricted. -/
def Matches : {A : sig.Ty} → Tm sig .pure Γ A → (model N).ty A → Prop
  | .base _, _, _ | .unit, _, _ => True
  | .zero, _, x => x.elim
  | .prod _ _, v, x => ∃ a b, VEqv v (.pair a b) ∧ Matches a x.1 ∧ Matches b x.2
  | .sum _ _, v, .inl x => ∃ a, VEqv v (.inl a) ∧ Matches a x
  | .sum _ _, v, .inr y => ∃ b, VEqv v (.inr b) ∧ Matches b y

/-- A symbolic substitution selects the control shape of a concrete environment. -/
def Fits {Δ : Ctx sig} (σ : Subst Γ Δ) (γ : (model N).env Γ) : Prop :=
  ∀ ⦃A⦄ (x : Var Γ A), Matches (σ x) ((model N).var x γ)

end SSA.ReturningRecords

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PreorderGeneral

/-! # Ordered readback and Elgot conservativity for a preorder on primitives

Scope:
- closed syntax, all primitives effectful, purity test `false`, every bound
  context;
- a type-preserving preorder on primitives. The signature `PSig K P src trg`
  has primitives `⟨k, p⟩` of type `src k → trg k`, and each fibre `P k`
  carries a `Preorder`. Antisymmetry is not assumed, so equivalent primitives
  and cycles are allowed;
- the theory `preTheory`: `op ⟨k, p⟩ t ⊑ op ⟨k, q⟩ t` whenever `p ≤ q`, with
  abort sequencing.

The separator is the preorder trace model (`orun`). A primitive answers with
the own-labelled pending tags and exchanges of every primitive below it, at
the same operand.

Results:
- `oeval_mono` and `pre_sound`: the model satisfies every axiom, by inclusion
  of downsets.
- `refine_of_orun` (**readback at every bound context**): inclusion of runs
  at every environment implies refinement. At request heads:
  - the left head's own pending tag occurs on the right only as the tag of a
    primitive below the right head, which gives `p ≤ q` and equal operands;
  - the left head's own labelled exchange recovers the right continuation at
    the same reply, whichever lower alternative of the right head supplied
    the exchange;
  - contexts are reduced to atomic ones as in #8157.
- `refinement_iff_orun` and **`refinement_iff_valid`**: refinement over the
  preorder theory is exactly inclusion of runs. It is also exactly validity in
  the locally small ordered strong Elgot class.
- `op_refines_iff`: at an inhabited operand type, `op ⟨k, p⟩ x ⊑ op ⟨k, q⟩ x`
  is derivable exactly when `p ≤ q`.

Not covered:
- theories whose sides are not single primitive calls;
- comparisons between primitives of different types;
- free names;
- mixed purity.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Preorder (PSig preModel preTheory)
open scoped LetSeq.StraightLine.Structural

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => PSig K P src trg
local notation "Q" => Ordered.caseTheory (preTheory (K := K) (P := P) (src := src) (trg := trg))

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem preModel_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : Val α (src k)) :
    Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, p⟩ x) ⊆
      Tagged.outcomes ((preModel (K := K) (P := P) (src := src) (trg := trg)).eval ⟨k, q⟩ x) :=
  oeval_mono hpq x

/-- **Preorder readback at every bound context.** -/
theorem refine_of_orun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  refine_general_pre d e le

theorem refinement_iff_orun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      ∀ ρ : BoundEnv (Val α) Γ, Tagged.outcomes (orun d ρ) ⊆ Tagged.outcomes (orun e ρ) :=
  ⟨fun h ρ => orun_le_of_refinement d e h ρ, refine_general_pre d e⟩

/-- **Ordered strong Elgot conservativity for a preorder on primitives**, at every
bound context. -/
theorem refinement_iff_valid_pre {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      OrderedLocallySmallValidity false
        (Ordered.embedTheory (preTheory (K := K) (P := P) (src := src) (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement false h d e,
    fun hv => refine_general_pre d e (orun_le_of_valid d e hv)⟩

/-- **Primitive comparison is the preorder**, at an inhabited operand type. -/
theorem op_refines_iff {k : K} {p q : P k} (x : Val α (src k)) :
    Refinement false Γ₀ Q (BoundCtx.nil.snoc (src k)) (.op ⟨k, p⟩ (.bv 0)) (.op ⟨k, q⟩ (.bv 0))
      (trg k) ↔ p ≤ q :=
  op_refines_iff_proof x

/-- **Head criterion**: if a closed request on `⟨k, p⟩` refines one on `⟨k, q⟩`
at the same closed operand, then `p ≤ q`. The left head's pending tag must occur
on the right. -/
theorem head_le_of_refinement {k : K} {p q : P k} {A : Ty α}
    (a : Symbol (.nil : BoundCtx (Ty α) 0) (src k)) {k₁ l₁ : Tm Empty Σ' 1}
    (dk : Derivation Σ' Γ₀ (BoundCtx.nil.snoc (trg k)) k₁ A)
    (dl : Derivation Σ' Γ₀ (BoundCtx.nil.snoc (trg k)) l₁ A)
    (h : Refinement false Γ₀ Q .nil (.let₁ (.op ⟨k, p⟩ a.term) k₁) (.let₁ (.op ⟨k, q⟩ a.term) l₁) A) :
    p ≤ q :=
  head_le_of_refinement_proof a dk dl h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop

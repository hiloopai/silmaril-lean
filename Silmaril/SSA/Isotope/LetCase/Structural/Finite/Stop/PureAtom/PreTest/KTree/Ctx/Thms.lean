module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeCtx

/-! # Keyed normal forms over composite input contexts

`kterm_iff` / `kterm_iff_valid` compare any two typed terms over an
**atomic** input context. Here the input context is **arbitrary**: any finite
list of slots built from atoms, unit, empty, sums and products, nested.

**Plans are generated, not supplied.** `KPlan.synth`: every context has a keyed
opening plan (`CPlan`'s `shape` and `exch` nodes) for every pair of terms:
move a composite slot to the newest position, open it at each of its shapes,
and recurse on the number of composite slots. The keyed normalizer is total,
so the atomic leaves need no syntactic side condition.

**Results** (for any two typed terms over any context `Γ`):
- **`kctx_iff_runs`**: refinement is exactly inclusion of the runs of every test
  model at **every** valuation of `Γ` (soundness at every valuation, aliased
  codes included; the canonical codes are used only inside the keyed readback
  at each atomic leaf of the generated plan);
- **`kctx_iff_valid`**: refinement is exactly ordered strong Elgot validity of
  the **original** typed terms;
- **`kctx_iff_leaves`** / `kctx_iff_leaves_valid`: **split and reassembly via
  the canonical context leaves**. A leaf `c : CShape Γ` chooses one shape per
  slot; `CShape.assign c` gives each slot its symbolic value over the leaf's
  atoms (`CShape.flat c`). Refinement of the original terms is exactly
  refinement, equivalently validity (`ktree_iff_valid`), of their **computed**
  keyed normal forms `KTree.knorm d (CShape.assign c)` at every leaf. There, a
  slot of product type is a pair of atoms, so a generator applied to an exposed
  component is a symbolic test key, and a sum-typed slot has taken one branch;
- `KTree.trun_knorm`: the keyed normal form under an assignment runs the term at
  the assignment's values; `cshape_decomp`: every valuation of `Γ` is the value
  of some leaf's assignment.

**Assumptions kept explicit.** There are no equations between generators
(distinct symbolic keys are never identified; generator results are opaque
codes). The signature is the test signature: pure generators, the test, and
visible requests (any reply types, the empty one included); `abort` is
normalized (`KTree.Norm`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KP" => KPlan G gsrc gtrg K P src trg a₀

/-- **Every context has a keyed opening plan** for every pair of terms. -/
theorem KPlan.synth {A : Ty α} {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} :
    KP A Γ t u :=
  PreTestProofs.kplan_synth _ le_rfl

/-- Every canonical leaf's context is atomic. -/
theorem CShape.atomic {n : Nat} {Γ : BoundCtx (Ty α) n} (c : CShape Γ) :
    Atomic (CShape.flat c).2 :=
  PreTestProofs.cshape_atomic c

/-- **Every valuation is the value of a canonical leaf's assignment.** -/
theorem cshape_decomp {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Γ) :
    ∃ (c : CShape Γ) (ρ' : BoundEnv (CVal α Σ') (CShape.flat c).2),
      (fun i => ((CShape.assign c : FAssign Σ' Γ _) i).eval ρ') = ρ :=
  PreTestProofs.cshape_decomp ρ

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "V" => OrderedLocallySmallValidity TEff.pure
  (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
    (src := src) (trg := trg) (a₀ := a₀)))

/-- **The keyed normal form runs the term at the assignment's values.** -/
theorem KTree.trun_knorm (δ : Code Σ' → Bool) {n m : Nat} {Γ : BoundCtx (Ty α) n}
    {Δ : BoundCtx (Ty α) m} {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A)
    (σ : FAssign Σ' Γ Δ) (ρ : BoundEnv (CVal α Σ') Δ) :
    trun δ (KTree.knorm d σ).termDer ρ = trun δ d (fun i => (σ i).eval ρ) :=
  PreTestProofs.trun_knorm δ d σ ρ

/-- **Any two typed terms over any input context, by runs at every valuation.** -/
theorem kctx_iff_runs {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
        Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  ⟨fun h δ ρ => trun_le_of_refinement δ d e h ρ, PreTestProofs.kctx_refine d e⟩

/-- **Ordered strong Elgot conservativity for any two typed terms over any input
context**, of the original typed terms. -/
theorem kctx_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => PreTestProofs.kctx_refine d e
      (fun δ ρ => PreTestProofs.trun_le_of_valid δ d e hv ρ)⟩

/-- **Split and reassembly via the canonical context leaves**: refinement is
refinement of the computed keyed normal forms at every leaf. -/
theorem kctx_iff_leaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ c : CShape Γ, Refinement TEff.pure Γ₀ Q (CShape.flat c).2
        (KTree.knorm d (CShape.assign c)).term (KTree.knorm e (CShape.assign c)).term A :=
  PreTestProofs.kctx_iff_leaves d e

/-- **Split and reassembly via the canonical context leaves, by validity** of
the computed keyed trees (`ktree_iff_valid` at every leaf). -/
theorem kctx_iff_leaves_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ c : CShape Γ,
        V (Morphism.CaseIter.derivation (KTree.knorm d (CShape.assign c)).termDer)
          (Morphism.CaseIter.derivation (KTree.knorm e (CShape.assign c)).termDer) :=
  (kctx_iff_leaves d e).trans (forall_congr' fun c =>
    ktree_iff_valid (CShape.atomic c) _ _ (KTree.knorm_tleaves d _)
      (KTree.knorm_tleaves e _))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

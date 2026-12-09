module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms

/-! # Ordered Elgot conservativity with pure generators beside a primitive preorder

Scope:
- closed syntax over `GSig G gsrc gty K P src trg`:
  - **pure generators** `gen g : gsrc g → gty g` with any argument type
    (unit, atoms, sums, products, empty) and an atom result. They are the only
    primitives passing the purity test `false`, and their applications may
    nest;
  - **effectful primitives** `prim k p : src k → trg k`, with a `Preorder` on
    each fibre `P k`;
- the theory `genTheory`: `op (prim k p) t ⊑ op (prim k q) t` whenever
  `p ≤ q`, with abort sequencing. No axiom mentions a pure generator;
- every bound context.

These are the `PreProd` results specialized to atom results.

The separator is the ordered code model `ocodeModel` (`ocrun`):
- a pure generator is a function. On `x` it answers at once with the
  application code `Code.app (gen g) (encode x)`, built on the exact typed code
  of `x`. In the Kleisli model it is a central pure map, never a pending
  request;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it, at the same operand code.

Results:
- `ocrun_free`: symbolic values, including nested generator applications, run
  purely to their codes;
- `free_eval_injective`: at the canonical input codes, symbolic values are
  determined by their codes, through nested applications. Readback uses the
  same injectivity at the fresh environments of reply shapes;
- `ocodeModel_mono`: a lower primitive has fewer outcomes;
- `refine_of_ocrun` (**readback at every bound context**): inclusion of runs
  at every environment implies refinement. Normal forms are `PHead`s, where a
  pure call is an application node inside a symbolic value:
  - operand reflection uses injectivity of codes;
  - request reflection gives a common fibre, `p ≤ q`, and equal symbolic
    operands;
  - reply reflection tests every reply shape with fresh input codes;
- `refinement_iff_ocrun_atomic`: at an atomic context, the canonical input
  codes `codeEnv` alone decide refinement;
- `refinement_iff_ocrun` and **`refinement_iff_valid`**: refinement is exactly
  inclusion of runs. It is also exactly validity in the locally small ordered
  strong Elgot class at purity test `false`, where the class interprets pure
  generators as central pure maps.

Not covered:
- pure generators with non-atom results: products of atoms and unit are in
  `PreProd`; sums and the empty type are not covered;
- equations, orders or other inequalities involving pure generators;
- arbitrary term axioms;
- free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gty : G → α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => GSig G gsrc gty K P src trg
local notation "Q" => Ordered.caseTheory (genTheory (G := G) (gsrc := gsrc) (gty := gty) (K := K)
  (P := P) (src := src) (trg := trg))

/-- **Pure generators give pure values**: a symbolic value runs purely to its code. -/
theorem ocrun_free {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Σ' false Δ A)
    (ρ : BoundEnv (CVal α Σ') Δ) : ocrun v.derivation ρ = pure (v.eval ρ) :=
  PreProd.ocrun_free v ρ

omit [∀ k, Preorder (P k)] in
/-- **Valuation injectivity**: at the canonical input codes, a symbolic value,
including nested generator applications, is determined by its code. -/
theorem free_eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) {A : Ty α} :
    Function.Injective (Free.eval (pe := false) (codeEnv hΔ) : Free Σ' false Δ A → CVal α Σ' A) :=
  PreProd.free_eval_injective hΔ

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem ocodeModel_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : CVal α Σ' (src k)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P) (src := src)
          (trg := trg)) (.prim k p) x) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P) (src := src)
          (trg := trg)) (.prim k q) x) :=
  PreProd.ocodeModel_mono hpq x

/-- **Readback at every bound context.** -/
theorem refine_of_ocrun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (CVal α Σ') Γ, Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  PreProd.refine_of_ocrun d e le

/-- Refinement includes runs at every environment. -/
theorem ocrun_le_of_refinement {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : Refinement false Γ₀ Q Γ t u A) (ρ : BoundEnv (CVal α Σ') Γ) :
    Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ) :=
  PreProd.ocrun_le_of_refinement d e h ρ

theorem refinement_iff_ocrun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      ∀ ρ : BoundEnv (CVal α Σ') Γ, Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ) :=
  ⟨fun h ρ => ocrun_le_of_refinement d e h ρ, refine_of_ocrun d e⟩

/-- At an atomic context, the canonical input codes alone decide refinement. -/
theorem refinement_iff_ocrun_atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ)
    {t u : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A) :
    Refinement false Γ₀ Q Δ t u A ↔
      Tagged.outcomes (ocrun d (codeEnv hΔ)) ⊆ Tagged.outcomes (ocrun e (codeEnv hΔ)) :=
  PreProd.refinement_iff_ocrun_atomic hΔ d e

/-- **Ordered strong Elgot conservativity with pure generators**, at every bound
context. -/
theorem refinement_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      OrderedLocallySmallValidity false
        (Ordered.embedTheory (genTheory (G := G) (gsrc := gsrc) (gty := gty) (K := K) (P := P)
          (src := src) (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  PreProd.refinement_iff_valid d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen

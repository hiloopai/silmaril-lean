module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreGen.Thms

/-! # Ordered Elgot conservativity with typed pure constants

Scope:
- closed syntax over `CSig C cty K P src trg`:
  - **typed pure constants** `const c : unit → cty c`, the only primitives
    passing the purity test `false`;
  - **effectful primitives** `prim k p : src k → trg k`, with a `Preorder` on
    each fibre `P k`;
- the theory `constTheory`: `op (prim k p) t ⊑ op (prim k q) t` whenever
  `p ≤ q`, with abort sequencing. No equation mentions a constant;
- every bound context.

These are the `PreGen` results specialized to pure generators with unit
arguments.

The separator is the ordered code model `ocodeModel` (`ocrun`):
- a constant answers at once with its own code `Code.app (const c) Code.unit`.
  It is a central pure map in the Kleisli model, never a pending request;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it, at the same operand code.

Results:
- `ocrun_free`: symbolic values, including constant nodes, run purely to
  their codes;
- `ocodeModel_mono`: a lower primitive has fewer outcomes;
- `refine_of_ocrun` (**readback at every bound context**): inclusion of runs
  at every environment implies refinement. Normal forms are `PHead`s, where a
  constant call is an application node inside a symbolic value:
  - operand reflection uses injectivity of codes at separated input
    environments, so different constants stay distinct;
  - request reflection gives a common fibre, `p ≤ q`, and equal symbolic
    operands;
  - reply reflection tests every reply shape with fresh input codes;
- `refinement_iff_ocrun_atomic`: at an atomic context, the canonical input
  codes `codeEnv` alone decide refinement;
- `refinement_iff_ocrun` and **`refinement_iff_valid`**: refinement is exactly
  inclusion of runs. It is also exactly validity in the locally small ordered
  strong Elgot class at purity test `false`, where the class interprets
  constants as central pure maps.

Not covered:
- pure generators with non-unit arguments: see `PreGen`;
- pure generators with non-atom results;
- preorders or other inequalities involving pure generators;
- equations between pure terms, or arbitrary term axioms;
- free names.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

variable {C : Type} {α : Type} {cty : C → α} {K : Type} {P : K → Type} {src trg : K → Ty α}
  [∀ k, Preorder (P k)]

local notation "Σ'" => CSig C cty K P src trg
local notation "Q" => Ordered.caseTheory (constTheory (C := C) (cty := cty) (K := K) (P := P)
  (src := src) (trg := trg))

/-- **Constants are pure values**: a symbolic value runs purely to its code. -/
theorem ocrun_free {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Σ' false Δ A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') Δ) : ocrun v.derivation ρ = pure (v.eval ρ) :=
  PreGen.ocrun_free v ρ

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem ocodeModel_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : CVal α Σ' (src k)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (C := C) (cty := cty) (K := K) (P := P) (src := src) (trg := trg))
        (.prim k p) x) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (C := C) (cty := cty) (K := K) (P := P) (src := src) (trg := trg))
        (.prim k q) x) :=
  PreGen.ocodeModel_mono hpq x

/-- **Readback at every bound context.** -/
theorem refine_of_ocrun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (CVal α Σ') Γ, Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  PreGen.refine_of_ocrun d e le

/-- Refinement includes runs at every environment. -/
theorem ocrun_le_of_refinement {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : Refinement false Γ₀ Q Γ t u A) (ρ : BoundEnv (CVal α Σ') Γ) :
    Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ) :=
  PreGen.ocrun_le_of_refinement d e h ρ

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
  PreGen.refinement_iff_ocrun_atomic hΔ d e

/-- **Ordered strong Elgot conservativity with typed pure constants**, at every
bound context. -/
theorem refinement_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      OrderedLocallySmallValidity false
        (Ordered.embedTheory (constTheory (C := C) (cty := cty) (K := K) (P := P) (src := src)
          (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  PreGen.refinement_iff_valid d e

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Valid
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Expand

/-! # Ordered Elgot conservativity with product-tree pure generators

Scope:
- closed syntax over `PrSig G gsrc gtrg K P src trg`:
  - **pure generators** `gen g : gsrc g → (gtrg g).ty`, with any argument type
    and a finite product tree of atoms and unit as result (`PTy`: no sums, no
    empty type). They are the only primitives passing the purity test `false`,
    and their applications may nest;
  - **effectful primitives** `prim k p : src k → trg k`, with a `Preorder` on
    each fibre `P k`;
- the theory `prodTheory`: `op (prim k p) t ⊑ op (prim k q) t` whenever
  `p ≤ q`, with abort sequencing. No axiom mentions a pure generator;
- every bound context.

**Typed paths to atomic leaves.** A pure call `g t` is derivably equal to
`expandCall g t = let x = t in tuple_p (proj_p (g x))`, with one projection
per typed path `p` to an atom leaf of the result. Unit contributes no leaf
(`expand_equiv`). The roundtrip is derived from argument sequencing and pure
pair and unit eta (`tuple_proj_equiv`), not assumed semantically. The argument
runs exactly once: an effectful argument of a unit-result generator stays
(`let x = t in ()`). Normal forms use the same leaves: a pure call in a symbolic
value is the tuple of its application nodes `Free.app (gen g) … p x`, one per
path.

The separator is the ordered code model `ocodeModel` (`ocrun`):
- a pure generator is a function. On `x` it answers at once with the value
  whose atom at path `p` is the code `Code.app (gen g) (pathTag p (encode x))`.
  In the Kleisli model it is a central pure map, never a pending request;
- an effectful primitive answers with the own-labelled pending tags and
  exchanges of every primitive below it, at the same operand code.

Results:
- `ocrun_free`: symbolic values, including leaf projections of nested
  applications, run purely to their codes;
- `free_eval_injective`: at the canonical input codes, symbolic values are
  determined by their codes. The path tag separates the leaves of one call;
- `expand_equiv`, `tuple_proj_equiv`, `refinement_expand_left/right`: the
  expansion and decoding roundtrips;
- `refine_of_ocrun` (**readback at every bound context**), `refinement_iff_ocrun`
  and `refinement_iff_ocrun_atomic`;
- **`refinement_iff_valid`**: refinement is exactly validity in the locally
  small ordered strong Elgot class at purity test `false`.

`PreGen` (atom results) is the specialization to trees `.atom a`.

Not covered:
- sum or empty components in pure results;
- equations, orders or other inequalities involving pure generators;
- arbitrary term axioms;
- free names (see `Syntactic.OpenPreGen` for atom results).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => PrSig G gsrc gtrg K P src trg
local notation "Q" => Ordered.caseTheory (prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K)
  (P := P) (src := src) (trg := trg))

/-- **Pure generators give pure values**: a symbolic value runs purely to its code. -/
theorem ocrun_free {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Σ' false Δ A)
    (ρ : BoundEnv (CVal α Σ') Δ) : ocrun v.derivation ρ = pure (v.eval ρ) :=
  PreProdProofs.ocrun_free v ρ

omit [∀ k, Preorder (P k)] in
/-- **Valuation injectivity**: at the canonical input codes, a symbolic value,
including nested generator applications, is determined by its code. -/
theorem free_eval_injective {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) {A : Ty α} :
    Function.Injective (Free.eval (pe := false) (codeEnv hΔ) : Free Σ' false Δ A → CVal α Σ' A) :=
  MixedProofs.eval_injective_of (MixedProofs.codeEnv_separated hΔ) (MixedProofs.codeEnv_bounded hΔ)

/-- **Inclusion of downsets**: a lower primitive has fewer outcomes. -/
theorem ocodeModel_mono {k : K} {p q : P k} (hpq : p ≤ q) (x : CVal α Σ' (src k)) :
    Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg)) (.prim k p) x) ⊆
      Tagged.outcomes (Isotope.Semantics.InstructionModel.eval
        (ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
          (trg := trg)) (.prim k q) x) :=
  PreProdProofs.oeval_mono hpq x

/-- **Readback at every bound context.** -/
theorem refine_of_ocrun {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (le : ∀ ρ : BoundEnv (CVal α Σ') Γ, Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ)) :
    Refinement false Γ₀ Q Γ t u A :=
  PreProdProofs.refine_general_gen d e le

/-- Refinement includes runs at every environment. -/
theorem ocrun_le_of_refinement {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A)
    (h : Refinement false Γ₀ Q Γ t u A) (ρ : BoundEnv (CVal α Σ') Γ) :
    Tagged.outcomes (ocrun d ρ) ⊆ Tagged.outcomes (ocrun e ρ) :=
  PreProdProofs.ocrun_le_of_valid d e (Ordered.valid_of_refinement false h d e) ρ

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
  ⟨fun h => ocrun_le_of_refinement d e h _, PreProdProofs.refine_atomic_gen hΔ d e⟩

omit [∀ k, Preorder (P k)] in
/-- **Expansion roundtrip**: a pure call equals the single binding of its
argument followed by the tuple of its atom-result projections. This is derivable
from argument sequencing and pure pair and unit eta. The argument may be
effectful: it runs once, even when the result has no leaf. -/
theorem expand_equiv {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    (ht : HasType Σ' Γ₀ Δ t (gsrc g)) :
    Equiv false Γ₀ Δ (.op (.gen g) t) (expandCall g t) (gtrg g).ty :=
  PreProdProofs.expand_equiv g ht

omit [∀ k, Preorder (P k)] in
theorem expand_typed {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    (ht : HasType Σ' Γ₀ Δ t (gsrc g)) : HasType Σ' Γ₀ Δ (expandCall g t) (gtrg g).ty :=
  PreProdProofs.expand_typed g ht

omit [∀ k, Preorder (P k)] in
/-- **Decoding roundtrip**: a pure term of a product tree is the tuple of its
leaf projections. -/
theorem tuple_proj_equiv (T : PTy α) {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    (hp : LocallyNameless.Pure false t) (ht : HasType Σ' Γ₀ Δ t T.ty) :
    Equiv false Γ₀ Δ t (tupleTm T (fun _ p => projTerm p t)) T.ty :=
  PreProdProofs.tuple_proj_equiv T hp ht

/-- Refinement is invariant under expanding a pure call, on either side. -/
theorem refinement_expand_left {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    {u : Tm Empty Σ' n} (ht : HasType Σ' Γ₀ Δ t (gsrc g)) :
    Refinement false Γ₀ Q Δ (.op (.gen g) t) u (gtrg g).ty ↔
      Refinement false Γ₀ Q Δ (expandCall g t) u (gtrg g).ty :=
  ⟨fun h => (Refinement.equiv (expand_equiv g ht).symm).trans h,
    fun h => (Refinement.equiv (expand_equiv g ht)).trans h⟩

theorem refinement_expand_right {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) {t : Tm Empty Σ' n}
    {u : Tm Empty Σ' n} (ht : HasType Σ' Γ₀ Δ t (gsrc g)) :
    Refinement false Γ₀ Q Δ u (.op (.gen g) t) (gtrg g).ty ↔
      Refinement false Γ₀ Q Δ u (expandCall g t) (gtrg g).ty :=
  ⟨fun h => h.trans (Refinement.equiv (expand_equiv g ht)),
    fun h => h.trans (Refinement.equiv (expand_equiv g ht).symm)⟩

/-- **Ordered strong Elgot conservativity with product-tree pure generators**, at every bound
context. -/
theorem refinement_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement false Γ₀ Q Γ t u A ↔
      OrderedLocallySmallValidity false
        (Ordered.embedTheory (prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg)))
        (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement false h d e,
    fun hv => refine_of_ocrun d e (PreProdProofs.ocrun_le_of_valid d e hv)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd

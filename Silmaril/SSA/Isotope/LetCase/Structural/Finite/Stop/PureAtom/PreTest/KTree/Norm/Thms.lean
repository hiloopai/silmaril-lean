module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeNorm

/-! # The keyed normalizer: every typed term, symbolic generator test keys

`ktree_iff_valid` compares given `KTree`s. Here the trees, and their symbolic
generator test keys, are **computed** from **every** typed term of the
signature (generators, tests, requests, `abort`) by `KTree.knorm`, and the
comparison is stated about the original terms. There is no syntactic
side condition: free names cannot occur (`Tm Empty`), and every other
constructor is normalized.

**Sequencing** (`normKK`, continuation-passing, left to right, each effect
once): an operation's operand is normalized before the operation, a pair's left
component before its right one, an injection's payload before the injection;
`let`, `let₂` and `case` continue through the bound term or scrutinee. The
continuation receives the symbolic value (`Free`) of the result: a generator
application's tuple of leaf projections, a test's branch, a request's reply
shape over fresh atoms. So a request's result may feed a generator, a test or
another request directly, and a test is keyed by the symbolic atom of its
operand (`g(x)` for an earlier reply `x`, `g(y)` for a reply component).

**Abort.** `abort a` (for `a` of the empty type) runs `a` and never returns
(the denotation binds `a`'s value into the empty eliminator). It is **not**
bottom: `a`'s effects stay observable. Its normal form is `a`'s, with the
continuation dropped: a computation of the empty type ends in a request whose
reply type is empty (built body `abort x`, no continuation), or in branches
that all do; there is no `Free` value of the empty type to continue with. So
work sequenced after an `abort` disappears from the normal form (derivably, by
the empty sequencing `abort a = let x = a in abort x` of `AbortEquiv`), while
requests before it remain.

**Results.**
- `KTree.knorm_equiv`: for every derivation and assignment of symbolic
  values, the substituted term is derivably equal (`AbortEquiv` at
  `TEff.pure`) to the term of its keyed normal form. The proof is syntactic:
  an operation's operand is sequenced by `bindOp`; a pair's components by pair
  eta and pair beta (`(a, b) = let x = a in let y = b in (x, y)`); an
  injection's payload by case eta and case beta (`inl a = let x = a in inl x`);
  `abort` by empty sequencing; a generator application is the tuple of its
  leaf projections (`PreProd` decoding roundtrip); a test is the test node
  keyed by the symbolic atom of its operand, and a request the request node on
  the symbolic operand (shape extensionality against the built body); let
  associativity and the commuting conversions at `let`, `let₂`, `case`. It does
  not use runs;
- `KTree.knorm_tleaves`: **every** leaf of the normal form is a symbolic value,
  so test-free (no fragment hypothesis); `KTree.knorm_spec` combines both at
  an atomic context under the identity assignment;
- **`kterm_iff`** / **`kterm_iff_valid`**: at an atomic context, refinement of
  **any two typed terms** is exactly inclusion of their runs in every test
  model at the canonical codes, and exactly ordered strong Elgot validity of
  the original typed terms;
- `kterm_iff_norm` / `kterm_iff_norm_valid`: refinement is refinement of the
  computed normal forms (under the identity assignment `FAssign.ofAtomic`, the
  normal forms of concrete terms compute), and, by `ktree_iff_valid`, validity
  of the computed trees.

**Assumptions.** There are no equations between generators (distinct symbolic
keys stay distinct; a generator application is never identified with a slot
or another application). Input contexts are atomic here; `KTree.Ctx` extends
the results to every finite input context, with generated plans.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (AbortEquiv Derivation HasType Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **The keyed normal form is derivably equal to the substituted term.** -/
theorem KTree.knorm_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (FAssign.terms σ)) (KTree.knorm d σ).term A :=
  PreTestProofs.knorm_equiv d σ

/-- **Every leaf of the keyed normal form is test-free.** -/
theorem KTree.knorm_tleaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : FAssign Σ' Γ Δ) :
    (KTree.knorm d σ).TLeaves :=
  PreTestProofs.knorm_tleaves d σ

/-- **At an atomic context, the keyed normal form of a term** (under the
identity assignment) has test-free leaves and is derivably the term. -/
theorem KTree.knorm_spec {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) :
    (KTree.knorm d (FAssign.ofAtomic hΓ)).TLeaves ∧
      AbortEquiv TEff.pure Γ₀ Γ t (KTree.knorm d (FAssign.ofAtomic hΓ)).term A :=
  PreTestProofs.knorm_spec hΓ d

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "V" => OrderedLocallySmallValidity TEff.pure
  (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
    (src := src) (trg := trg) (a₀ := a₀)))

/-- **Terms are compared through their keyed normal forms.** -/
theorem kterm_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      Refinement TEff.pure Γ₀ Q Γ (KTree.knorm d (FAssign.ofAtomic hΓ)).term
        (KTree.knorm e (FAssign.ofAtomic hΓ)).term A :=
  PreTestProofs.kterm_iff_norm hΓ d e

/-- **Terms, by ordered strong Elgot validity of their computed keyed trees**
(`ktree_iff_valid` at the normal forms). -/
theorem kterm_iff_norm_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation (KTree.knorm d (FAssign.ofAtomic hΓ)).termDer)
        (Morphism.CaseIter.derivation (KTree.knorm e (FAssign.ofAtomic hΓ)).termDer) :=
  (kterm_iff_norm hΓ d e).trans
    (ktree_iff_valid hΓ _ _ (KTree.knorm_tleaves d _) (KTree.knorm_tleaves e _))

/-- **Any two typed terms at an atomic context, by runs at the canonical
codes.** -/
theorem kterm_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ e (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ d e h _, PreTestProofs.kterm_refine hΓ d e⟩

/-- **Ordered strong Elgot conservativity for any two typed terms** at an
atomic context. -/
theorem kterm_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => PreTestProofs.kterm_refine hΓ d e
      (fun δ => PreTestProofs.trun_le_of_valid δ d e hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

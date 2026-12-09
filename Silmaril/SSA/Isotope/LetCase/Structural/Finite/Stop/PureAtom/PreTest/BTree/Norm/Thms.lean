module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNorm

/-! # Normalizing a mixed syntax fragment: `BTree` witnesses without supplied trees

`btree_iff` and the composite-context theorems compare given `BTree`s. Here
the trees are **computed** from typed terms of the syntactic fragment `Frag`
by `BTree.norm`, and the comparison is stated about the original terms.

**Recognized computations** (`isComp`, a Boolean test on the syntax): value
syntax (variables, unit, pairs and injections of values), `test(v)` and
`r_p(v)` on value syntax `v`, and `let x = M in N`, `let (x, y) = M in N` and
`case M of inl x => N | inr y => N'` built from recognized computations. They
return values built from the slots, the test answers and the reply atoms; an
opaque test-free term is **never** a recognized computation.

**The fragment** (`Frag`, a predicate on the term alone). Recursively through
`let x = M in b`, `let (x, y) = M in c` and `case M of inl x => l | inr y => r`
whose bound term or scrutinee `M` is a recognized computation (both branches of
a `case` must be in the fragment); every other subterm is test-free (`TFree`)
and becomes a leaf. In particular:
- **aliases** `let z = a in …` and pure unpacking and casing over values;
- **tests of atoms and their aliases** `case test(v) of …`, and bound tests
  `let c = test(v) in …`;
- **requests** `let x = r_p(v) in …`, and requests as scrutinees
  `case r_p(v) of …`, `let (x, y) = r_p(v) in …`;
- **computations bound by `let`**, such as
  `let z = (case test(a) of inl _ => a | inr _ => s(a)) in … test(z) …`.
Every test-free term is in the fragment (`frag_of_tfree`).

**Covered outputs** of `normK` (the continuation-passing sequencing of a
recognized computation): a value continues at the identity renaming with its
symbolic value; `test(v)` is a test node on the atom slot of `v` continuing with
`inl ()` and `inr ()`; `r_p(v)` is a request node continuing at each reply shape
with the shape's value over its fresh atom slots; `let`, `let₂` and `case`
continue through the bound computation or scrutinee, then the body.

**Results.**
- `BTree.norm_equiv`: for **every** derivation and assignment of symbolic
  values, the substituted term is derivably equal (`AbortEquiv` at
  `TEff.pure`) to the term of its normal form. The proof is syntactic: let
  associativity and the commuting conversions (`bindLet`, `bindLetPair`,
  `bindPair`, `bindLetCase`, `bindCase`) sequence a computation into its
  continuation, so each computation runs exactly once and in order; at a
  request or test (a request with reply `unit + unit`), shape extensionality
  against the openings of the built body (`open_built`); and let, pair and case
  beta at returned values. It does not use runs, so the iffs below are not
  circular;
- `BTree.norm_tleaves`: on the fragment, the normal form has test-free leaves;
- **`frag_iff`** / **`frag_iff_valid`**: at an atomic context, refinement of two
  fragment terms is exactly inclusion of their runs in every test model at the
  canonical codes, and exactly ordered strong Elgot validity;
- `frag_iff_norm`: refinement is refinement of the normal forms (under the
  identity assignment `atomAssign`, the normal forms of concrete terms
  compute);
- **`frag_slot_iff`** / `frag_slot_iff_valid`: one composite newest slot after
  an atomic context: refinement is inclusion of the runs at **every**
  valuation, with the normal forms of the openings as the plan's witnesses;
  `frag_slot_iff_norm` compares those normal forms shape by shape.

**Not covered** (such terms are outside `Frag` unless the subterm is
test-free, in which case it is a leaf):
- tests or tested results that come from a pure generator call `g(v)` (the
  keyed normalizer of `KTree.Norm` covers those), or from any computation that
  is not recognized (an opaque test-free term is not read as a value);
- `abort`, free names, and pairs or injections whose components are not
  values, inside a bound computation or scrutinee;
- request or test operands that are not value syntax (generator applications
  are covered by `KTree.Norm`), and tests inside arguments;
- input contexts other than atomic ones and one composite newest slot after an
  atomic prefix (for those, `CPlan` takes witnesses).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (AbortEquiv Derivation HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- **The normal form is derivably equal to the substituted term.** -/
theorem BTree.norm_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) {m : Nat} {Δ : BoundCtx (Ty α) m} (σ : Assignment Γ Δ) :
    AbortEquiv TEff.pure Γ₀ Δ (t.bsubst (Assignment.terms σ)) (BTree.norm d σ).term A :=
  PreTestProofs.norm_equiv d σ

/-- **On the fragment, the normal form has test-free leaves.** -/
theorem BTree.norm_tleaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (hF : Frag t) {m : Nat} {Δ : BoundCtx (Ty α) m}
    (σ : Assignment Γ Δ) : (BTree.norm d σ).TLeaves :=
  PreTestProofs.norm_tleaves d hF σ

/-- Test-free terms are in the fragment. -/
theorem frag_of_tfree {n : Nat} {t : Tm Empty Σ' n} (h : TFree t) : Frag t :=
  PreTestProofs.frag_of_tfree t h

/-- The identity assignment of an atomic context reads each slot as itself. -/
theorem atomAssign_term {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) (i : Fin n) :
    ((atomAssign hΓ i).term : Tm Empty Σ' n) = .bv i :=
  PreTestProofs.atomAssign_term hΓ i

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "V" => OrderedLocallySmallValidity TEff.pure
  (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
    (src := src) (trg := trg) (a₀ := a₀)))

/-- **Fragment terms are compared through their normal forms**, under any
assignment of each slot to itself. -/
theorem frag_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (σ : Assignment Γ Γ)
    (hσ : ∀ i, ((σ i).term : Tm Empty Σ' n) = .bv i) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      Refinement TEff.pure Γ₀ Q Γ (BTree.norm d σ).term (BTree.norm e σ).term A :=
  PreTestProofs.frag_iff_norm d e σ hσ

/-- **Fragment terms at an atomic context, by runs at the canonical codes.** -/
theorem frag_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : Frag t)
    (he : Frag u) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ e (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ d e h _, PreTestProofs.frag_refine hΓ d e hd he⟩

/-- **Ordered strong Elgot conservativity for fragment terms** at an atomic
context. -/
theorem frag_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (hΓ : Atomic Γ) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) (hd : Frag t)
    (he : Frag u) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h d e,
    fun hv => PreTestProofs.frag_refine hΓ d e hd he
      (fun δ => PreTestProofs.trun_le_of_valid δ d e hv _)⟩

/-- **Fragment terms over one composite newest slot**, by runs at every
valuation. -/
theorem frag_slot_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    Refinement TEff.pure Γ₀ Q (Γ.snoc X) t u A ↔
      ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') (Γ.snoc X)),
        Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  ctx_iff_runs (PreTestProofs.fragSlotPlan hΓ d e hd he) d e

/-- **Ordered strong Elgot conservativity for fragment terms over one
composite newest slot.** -/
theorem frag_slot_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    Refinement TEff.pure Γ₀ Q (Γ.snoc X) t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  ctx_iff_valid (PreTestProofs.fragSlotPlan hΓ d e hd he) d e

/-- **Fragment terms over one composite newest slot, through the normal forms
of their openings.** -/
theorem frag_slot_iff_norm {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (hd : Frag t) (he : Frag u) :
    Refinement TEff.pure Γ₀ Q (Γ.snoc X) t u A ↔
      ∀ s : Shape X, Refinement TEff.pure Γ₀ Q (s.extend Γ).2
        (BTree.norm d (openAssign (atomAssign hΓ) s)).term
        (BTree.norm e (openAssign (atomAssign hΓ) s)).term A :=
  PreTestProofs.frag_slot_iff_norm hΓ d e hd he


end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

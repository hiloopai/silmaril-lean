module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque

/-! # Independent trees with opaque test-free leaves

This lifts the symbolic-value-leaf restriction of `tree_iff`. Scope: closed
syntax over `PreTest.TSig`, an **atomic** bound context, and two terms given by
independent one-sided request/test trees whose leaves are **arbitrary typed
test-free terms**: they may make requests, bind pure aliases, call pure
generators, and so on. A test-free term on its own is a tree with one leaf
(`term_tree_iff`, `tree_term_iff`).

**`tree_iff_opaque` / `tree_iff_opaque_valid`**: refinement is exactly run
inclusion in every test model at the canonical input codes, and exactly ordered
strong Elgot validity at `TEff.pure`.

Method (`PreTestProofs.tree_read_opaque`, `readTO`, `readOT`):
- tests on either side are split as in `tree_iff`; a test is inserted into an
  opaque leaf by `case_insert`;
- when an explicit request meets an opaque leaf, the leaf is normalized by
  `PreProd`'s head normalization (`MixedProofs.pnormalize_atomic`, transported
  from purity `false` by `abortEquiv_mono`). The runs force its head: a value head
  contradicts the request; a request head has the same key, a label ordered
  against the explicit one, and an operand whose code is the slot's, hence, by
  injectivity of symbolic values at separated codes, **is** that slot
  (`operand_var`). So the leaf is derivably `let x = r_q(x_i) in body`, and
  `body` is again a test-indifferent leaf (`indiff_body`, by reply
  cancellation). The comparison recurses on the explicit continuation and
  `body` at a fresh reply code;
- when the explicit request has a **pair reply** (`Skel.req2`,
  `let (y, z) = r_p(v) in N`), the leaf's head binds the reply whole,
  `let x = r_q(v) in body` with `x : a × b`. The explicit node is rewritten
  derivably as `let x = r_p(v) in let (y, z) = x in N` (`Equiv.bindPair`), and
  `body` as `let (y, z) = x in body[(y, z)/x]` (pair extensionality,
  `pair_replay`); the reindexed body is again test-indifferent
  (`indiff_pairBody`). Reply cancellation at the pair of distinct fresh codes
  `(input N, input (N + 1))` gives the run inclusion of the two pair
  continuations, and the comparison recurses in the flattened atomic context
  `Γ, a, b`;
- when the explicit request has a **sum reply** (`Skel.reqS`,
  `case r_p(v) of inl y => L | inr z => R`), the leaf's head again binds the
  reply whole, `let x = r_q(v) in body` with `x : a + b`. The explicit node is
  rewritten derivably as `let x = r_p(v) in case x of inl y => L | inr z => R`
  (`Equiv.bindCase`), and `body` as
  `case x of inl y => body[inl y/x] | inr z => body[inr z/x]` (`split_slot`);
  both specializations are again test-indifferent (`indiff_inlBody`,
  `indiff_inrBody`). Reply cancellation at `inl (input N)` and at
  `inr (input N)` gives the run inclusion of each branch, and each branch
  recurses in `Γ, a` or `Γ, b`;
- two leaves are compared by `PreProd`'s readback at the separated environment.

Exact coverage and side conditions:
- explicit requests in the trees have **typed `PreProd` symbolic operands**
  (`Free … false Γ (src k)`): slots, tuples and injections of symbolic values,
  and applications of pure product-tree generators. Operands are reflected by
  their codes: at a separated environment, equal codes give equal symbolic
  values (`MixedProofs.eval_injective_of`), so two request heads, or a request
  head of an opaque leaf, are matched without any syntactic slot equality;
- replies of explicit requests are **atoms** (`Skel.req`), **pairs of
  atoms** (`Skel.req2`) or **sums of atoms** (`Skel.reqS`), and the contexts
  are atomic. A buried request inside
  a leaf is arbitrary, but when it meets an explicit request it is forced to
  the same key and operand, hence the same reply type. Soundness covers every
  reply, including pair replies whose components coincide with each other or
  with earlier codes and sum payloads that alias earlier codes; only readback
  picks fresh codes;
- `PreProd`'s normal heads are values and requests only; a stop or abort is not
  a separate head (an abort can only follow a request with an empty reply), so
  no abort head is exposed;
- tests are on slots, and only in the trees; leaves are test-free;
- no pure equations or orders involving the test, and no term-level atom
  equality. This is not a completeness result for all mixed-purity syntax:
  terms with tests inside opaque subterms, or tests on non-slot expressions, are
  outside it.

Composite replies in `Skel` trees: the reply shapes **atom**, **atom × atom**
and **atom + atom** (summands of any two atom sorts), each against the same
shape (tree against tree) and against an opaque leaf in both directions, with
dedicated reindexings (`Equiv.bindPair` with `pair_replay`, `Equiv.bindCase`
with `split_slot`). **Arbitrary** finite reply types (atoms, unit, products,
sums, nested) are handled generically, through the finite shape decomposition
and `refine_shape_ext_at`, by the per-shape request interface and the
`GTree` frontend of `PreTest/Shape/Thms` (generic requests aligned with
generic requests, or against test-free terms); `Skel` itself has no generic
request node.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀
local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Independent trees with opaque test-free leaves.** -/
theorem tree_iff_opaque {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : SK Γ A) :
    Refinement TEff.pure Γ₀ Q Γ (T.term true) (U.term true) A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ (U.termDer true) (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.tree_refine_opaque hΓ T U⟩

/-- **Ordered strong Elgot conservativity for trees with opaque leaves.** -/
theorem tree_iff_opaque_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : SK Γ A) :
    Refinement TEff.pure Γ₀ Q Γ (T.term true) (U.term true) A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation (T.termDer true))
        (Morphism.CaseIter.derivation (U.termDer true)) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.tree_refine_opaque hΓ T U
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

/-- A tree against a test-free term. -/
theorem tree_term_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T : SK Γ A)
    {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A) (ht : TFree t) :
    Refinement TEff.pure Γ₀ Q Γ (T.term true) t A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ d (codeEnv hΓ)) :=
  tree_iff_opaque hΓ T (.leaf d d ht ht)

/-- A test-free term against a tree. -/
theorem term_tree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T : SK Γ A)
    {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A) (ht : TFree t) :
    Refinement TEff.pure Γ₀ Q Γ t (T.term true) A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) :=
  tree_iff_opaque hΓ (.leaf d d ht ht) T

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

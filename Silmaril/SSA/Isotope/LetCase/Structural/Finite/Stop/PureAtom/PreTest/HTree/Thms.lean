module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.HTreeRead

/-! # Independent request/test trees with generic reply shapes

This removes the alignment hypothesis of `gtree_iff`. Scope: closed syntax over
`PreTest.TSig`, an **atomic** bound context, and two **independent** `HTree`s
(one inductive frontend: test nodes, generic request nodes for **any** finite
reply type built from atoms, unit, products and sums, and test-free leaves):

**`htree_iff` / `htree_iff_valid`**: for coherent, `Local` trees with test-free
leaves, refinement is exactly run inclusion in every test model at the
canonical input codes, and exactly ordered strong Elgot validity at
`TEff.pure`. A test-free term is a one-leaf tree, so a tree against a test-free
term is a special case.

Method (`PreTestProofs.hread`, by induction on the total size, along a partial
assignment of test answers):
- **a test against anything**: whenever either frontier is a test of a slot `x`
  (before a generic request, or between requests on a reply atom), both trees
  are split on `x`: the other side gets the test by `case_insert`, and both are
  pruned of their tests of `x` above their generic requests (`split_equivH`).
  No shared shape or syntax is assumed: a test on one side may face a generic
  request or an opaque leaf on the other;
- **known tests across a request**: by `Local`, nothing below a generic request
  tests a slot from before it, so pruning stops at requests; a known answer
  stays valid in every reply continuation, whose fresh atom slots carry codes
  never answered before (`fresh_new`, `avoid_fresh`);
- **request against request**: keys, label order and operands by the left tag
  (operands by their codes at a separated environment); each reply shape's
  continuations are read at that shape's fresh atom slots
  (`request_cancel_shape`) and reassembled under one request
  (`request_reassemble`);
- **request against an opaque leaf**, either way: the leaf's head is exposed by
  `PreProd`'s head normalization; each shape's opening of its body is again an
  opaque leaf (`indiff_open`), compared with the request's continuation tree;
- **two opaque leaves**: `PreProd`'s readback.

Soundness (`→`) holds for every test model and every reply, including replies
whose payload codes alias inputs, earlier replies or each other.

Restrictions:
- **`Local`**: below a generic request, tests are only on that request's reply
  atoms or later slots, and the request's `body` tests only variables it binds
  itself; re-testing a slot from before a request inside its continuation is
  not covered here. `PreTest/BTree/Thms` covers re-tests through requests, for
  trees whose request bodies are built from their per-shape continuations;
- **`Coherent`**: each reply shape's continuation tree is derivably the shape's
  opening of the request's `body`; trees are given syntax, and there is no
  normalization of arbitrary mixed syntax into them, and no completeness claim
  for arbitrary mixed syntax (tests inside opaque subterms, tests on non-slot
  expressions);
- **contexts**: the input context is atomic;
- the `Skel`-based theorems are unchanged; `HTree` does not interoperate with
  `Skel` subtrees.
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
local notation "HT" => HTree G gsrc gtrg K P src trg a₀
local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Restricted iff for independent trees with generic reply shapes.** -/
theorem htree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : HT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves) (cT : T.Coherent) (cU : U.Coherent) (lT : T.Local)
    (lU : U.Local) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ U.termDer (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _,
    PreTestProofs.htree_refine hΓ T U hT hU cT cU lT lU⟩

/-- **Ordered strong Elgot conservativity for independent trees with generic
reply shapes.** -/
theorem htree_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : HT Γ A) (hT : T.TLeaves) (hU : U.TLeaves) (cT : T.Coherent) (cU : U.Coherent)
    (lT : T.Local) (lU : U.Local) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation T.termDer) (Morphism.CaseIter.derivation U.termDer) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.htree_refine hΓ T U hT hU cT cU lT lU
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

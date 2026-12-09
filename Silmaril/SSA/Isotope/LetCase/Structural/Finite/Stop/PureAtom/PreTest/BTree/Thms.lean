module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpen

/-! # Re-tests through generic requests

This removes the `Local` restriction of `htree_iff`. Scope: closed syntax over
`PreTest.TSig`, an **atomic** bound context, and two **independent** `BTree`s:
test nodes **anywhere** (before a request, on its reply atoms, and on slots from
before a request inside its reply continuations, re-tests after nested product
and sum replies included), generic requests for any finite reply type built
from atoms, unit, products and sums, and **arbitrary typed test-free leaves**
(opaque: they may make requests behind pure aliases, call pure generators,
and so on; a test-free term is a one-leaf tree).

A request's body is **built** from its per-shape continuation trees
(`elimAt`): a `case` per sum, a `let₂` per product, nothing for unit, and an
atom is already a slot; each continuation is renamed into the elimination's
context by `Shape.elimRen` (typed weakening of the older slots, the fresh atoms
at their eliminated slots). So body and continuations cannot disagree.

**`BTree.split_equiv`** (pruning through requests): splitting a tree on a slot
`x` and pruning every test of `x`, **through** the request bodies and into every
reply continuation at `x`'s weakened slot, is derivable. At a request, the
known answer passes through the built body (`replTest_elimAt`, `elimAt_rename`)
into each continuation (`PreTestProofs.prune_knownB`).

**`btree_iff` / `btree_iff_valid`**: refinement is exactly run inclusion in
every test model at the canonical input codes, and exactly ordered strong Elgot
validity at `TEff.pure`. No alignment, coherence or locality hypothesis.

**Opening a built body** (`PreTestProofs.open_built`): substituting the value
of a reply shape `s` for the whole reply binder of a built body is derivably
`s`'s continuation (case, pair and let beta along the elimination, with the
typed renamings of `Shape.elimRen` undone by `extSubst`).

Method (`PreTestProofs.bread`): a test on either side splits both trees, with
pruning through requests (an opaque leaf gets the test by `case_insert` and is
not pruned); a request against a request is matched by key, label order and
operand code, each reply shape's continuations are compared at that shape's
fresh atom slots (exchange cancellation, `trun_body_shape`) and reassembled
under one request by congruence of the built body; **a request against an
opaque leaf, in either direction**, exposes the leaf's request head by
`PreProd`'s head normalization: the head binds the reply whole, each shape's
opening of its body is again an opaque leaf (`indiff_open`), the per-shape
comparisons reassemble by shape extensionality (`request_reassemble`), and the
built side is related to its openings by `open_built`; two opaque leaves are
read back by `PreProd`.

Leaves: user trees have **syntactically** test-free leaves (`TLeaves`), and
pruning is the identity on leaves. During readback, the exposed openings are
leaves that are only **semantically** test-indifferent (`Indiff`); the
invariant `GoodB` allows such a leaf only as a whole frontier, never below a
test or request.

Soundness (`→`) holds for every test model and every reply, including replies
whose payload codes alias inputs, earlier replies or each other; only readback
picks fresh codes.

Restrictions: trees are given syntax, with no normalization of arbitrary mixed syntax
into them and no completeness claim for arbitrary mixed syntax; the input
context is atomic (composite input contexts are opened by shape down to these
trees in `BTree.Ctx`); `Skel`, `GTree` and `HTree` and their theorems are
unchanged.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Equiv Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-- **Pruning through requests**: splitting a tree on `x` and resolving every
test of `x`, including inside reply continuations, is derivable. -/
theorem BTree.split_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (T : BT Γ A) (hT : T.TLeaves) :
    Equiv TEff.pure Γ₀ Γ T.term
      (BTree.test x hx (T.pruneSlot x true) (T.pruneSlot x false)).term A :=
  PreTestProofs.split_equivB x hx T hT

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Restricted iff for independent trees with re-tests through generic
requests and opaque test-free leaves.** -/
theorem btree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : BT Γ A)
    (hT : T.TLeaves) (hU : U.TLeaves) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ U.termDer (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.btree_refine hΓ T U hT hU⟩

/-- **Ordered strong Elgot conservativity for independent trees with re-tests
through generic requests and opaque test-free leaves.** -/
theorem btree_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : BT Γ A) (hT : T.TLeaves) (hU : U.TLeaves) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation T.termDer) (Morphism.CaseIter.derivation U.termDer) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.btree_refine hΓ T U hT hU
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

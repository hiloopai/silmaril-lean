module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeCtx

/-! # `BTree` reflection over composite input contexts

`btree_iff` compares two trees over an **atomic** input context. Here the
input context may have composite slots (products, sums, unit, nested): each
is opened at its finitely many shapes, along an opening plan
`W : CPlan Γ t u A` that ends, for every combination of input shapes, in a
pair of `BTree` witnesses over the flattened atom slots, each derivably equal
(`AbortEquiv`) to the corresponding opening of `t` or `u`.

- **`ctx_iff_runs`**: refinement is exactly inclusion of the runs of every test
  model at **every** valuation of the input context. Soundness (`→`) holds
  whatever the codes of the input atoms, including aliased ones; distinct
  canonical codes are used only inside the readback of each pair of witnesses;
- **`ctx_iff_valid`**: refinement is exactly ordered strong Elgot validity at
  `TEff.pure`;
- **`ctx_iff_leaves`** / **`ctx_iff_leaves_valid`**: refinement of the original
  terms is exactly refinement, equivalently validity (`btree_iff_valid`), of
  the respective witnesses at every leaf;
- **`slot_iff`** / **`built_iff`**: one composite slot `X` after an atomic
  context, with one witness per shape of `X` on each side; for terms built by
  eliminating the slot (`BTree.built`) the witnesses are the trees of the
  shapes themselves (`built_open`).

Method: a `shape` node pulls the runs of the openings back to the runs of the
original terms at the shape's value, and reassembles refinements by `PreProd`'s
shape extensionality (`refine_shape_ext_at`); an `exch` node moves a slot to the
newest position and back by typed renamings; a leaf compares its witnesses by
`btree_refine`, with derivable equality on both sides.

Restrictions: the plan and its witnesses are **assumed**: nothing here
normalizes arbitrary mixed syntax into trees or constructs plans (for terms of
the syntactic fragment `Frag`, `BTree.Norm` computes the witnesses of one
composite slot after an atomic prefix; for the keyed normalizer, which is
total, `KTree.Ctx` generates keyed plans for every context and term). Witnesses
satisfy the restrictions of `btree_iff` (given syntax, test-free leaves).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀
local notation "CP" => CPlan G gsrc gtrg K P src trg a₀

/-- **Opening a slot at a shape preserves derivable equality.** -/
theorem open_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (s : Shape X)
    {t u : Tm Empty Σ' (n + 1)} (h : Equiv TEff.pure Γ₀ (Γ.snoc X) t u A) :
    Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (s.open Γ u) A :=
  PreTestProofs.open_equiv s h

/-- **A built term opens to the tree of the shape.** -/
theorem BTree.built_open {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α}
    (C : (s : Shape X) → BT (s.extend Γ).2 A) (s : Shape X) :
    Equiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ (BTree.built C)) (C s).term A :=
  PreTestProofs.built_open C s

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "V" => OrderedLocallySmallValidity TEff.pure
  (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
    (src := src) (trg := trg) (a₀ := a₀)))

/-- **Composite input contexts, by runs at every valuation.** -/
theorem ctx_iff_runs {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      ∀ (δ : Code Σ' → Bool) (ρ : BoundEnv (CVal α Σ') Γ),
        Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) :=
  PreTestProofs.ctx_iff_runs W d e

/-- **Ordered strong Elgot conservativity over composite input contexts.** -/
theorem ctx_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      V (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e) :=
  PreTestProofs.ctx_iff_valid W d e

/-- **Refinement is refinement of the witnesses at every leaf.** -/
theorem ctx_iff_leaves {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      W.Leaves (fun {_} {Δ} T U => Refinement TEff.pure Γ₀ Q Δ T.term U.term A) :=
  PreTestProofs.ctx_iff_leaves W d e

/-- **Refinement is validity of the witnesses at every leaf** (`btree_iff_valid`). -/
theorem ctx_iff_leaves_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (W : CP A Γ t u) (d : Derivation Σ' Γ₀ Γ t A) (e : Derivation Σ' Γ₀ Γ u A) :
    Refinement TEff.pure Γ₀ Q Γ t u A ↔
      W.Leaves (fun T U => V (Morphism.CaseIter.derivation T.termDer)
        (Morphism.CaseIter.derivation U.termDer)) :=
  (PreTestProofs.ctx_iff_leaves W d e).trans (PreTestProofs.leaves_valid_iff W)

/-- **One composite slot** after an atomic context, with one witness per shape
on each side. -/
theorem slot_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    {t u : Tm Empty Σ' (n + 1)} (d : Derivation Σ' Γ₀ (Γ.snoc X) t A)
    (e : Derivation Σ' Γ₀ (Γ.snoc X) u A) (T U : (s : Shape X) → BT (s.extend Γ).2 A)
    (hT : ∀ s, (T s).TLeaves) (hU : ∀ s, (U s).TLeaves)
    (ht : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ t) (T s).term A)
    (hu : ∀ s, AbortEquiv TEff.pure Γ₀ (s.extend Γ).2 (s.open Γ u) (U s).term A) :
    Refinement TEff.pure Γ₀ Q (Γ.snoc X) t u A ↔
      ∀ s, Refinement TEff.pure Γ₀ Q (s.extend Γ).2 (T s).term (U s).term A :=
  PreTestProofs.slot_iff hΓ d e T U hT hU ht hu

/-- **Terms built by eliminating one composite slot**: refinement is
refinement of the trees of every shape. -/
theorem built_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {X A : Ty α} (hΓ : Atomic Γ)
    (C D : (s : Shape X) → BT (s.extend Γ).2 A) (hC : ∀ s, (C s).TLeaves)
    (hD : ∀ s, (D s).TLeaves) :
    Refinement TEff.pure Γ₀ Q (Γ.snoc X) (BTree.built C) (BTree.built D) A ↔
      ∀ s, Refinement TEff.pure Γ₀ Q (s.extend Γ).2 (C s).term (D s).term A :=
  slot_iff hΓ (BTree.builtDer C) (BTree.builtDer D) C D hC hD
    (fun s => .equiv (PreTestProofs.built_open C s)) (fun s => .equiv (PreTestProofs.built_open D s))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

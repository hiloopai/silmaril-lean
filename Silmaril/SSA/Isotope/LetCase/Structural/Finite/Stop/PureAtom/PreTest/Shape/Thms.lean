module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Shape.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.ShapeRead

/-! # Reply reflection through the finite shape decomposition

Scope: closed syntax over `PreTest.TSig`, atomic bound contexts, and requests
whose reply type `trg k` is **any** type built from atoms, unit, products, sums
(and the empty type). Replies are handled through the reply type's finite
shape decomposition (`Shape`), not constructor by constructor.

**The per-shape request interface** (any reply type):
- `trun_shape_open`: **typed reindexing** of a continuation — a shape's opening
  `s.open Γ body` (typed over the shape's fresh atom slots `s.extend Γ`) runs
  `body` at the shape's value, at every environment of the extension;
- `request_cancel_reply`: **soundness side** — two requests with the same key
  and operand whose runs are included have included continuations at **every**
  reply value, including payloads whose codes alias inputs, earlier replies, or
  each other;
- `request_reassemble`: **reassembly under one request** — refinements of the
  two continuations' openings, one per reply shape, and the label order give
  refinement of the two requests (shape extensionality,
  `PreProdProofs.refine_shape_ext_at`, then `let` congruence).

Readback (`PreTestProofs.gtree_read`, `gread_TO`, `gread_OT`) combines them:
the left request's pending tag fixes the key, the label order and the operand
(by its code at a separated environment); for every shape the continuations are
compared at that shape's canonical reply over **fresh** atom slots
(`MixedProofs.Shape.cfreshEnv`; a unit shape adds no slot), by exchange
cancellation; the per-shape results reassemble under one request.

**`gtree_iff` / `gtree_iff_valid`**: for two *aligned* coherent `GTree`s
(the same keys at their generic request nodes; labels, operands, bodies and
the `skel` subtrees below are free), refinement is exactly run inclusion in
every test model at the canonical input codes, and exactly ordered strong
Elgot validity. Below the generic requests, the `skel` subtrees are
independent request/test trees with opaque test-free leaves, read by
`tree_read_opaque` (tests of reply atoms included).

**`gtree_term_iff` / `term_gtree_iff`**: a coherent `GTree` against an
arbitrary typed **test-free** term, in either direction. The term's request
heads may bind a nested reply whole; they are exposed by `PreProd`'s head
normalization, and each shape's opening of the exposed body is again an
opaque leaf.

Not covered (outstanding):
- **alignment**: two `GTree`s with different generic request structure (for
  example a generic request against a `skel` subtree that starts with a test)
  are not compared by `gtree_iff`; only aligned pairs, and trees against
  test-free terms, are;
- **normalization**: `GTree`s and `Skel` trees are given syntax; there is no
  normalization of arbitrary mixed syntax into them, and no completeness for
  arbitrary terms with tests inside opaque subterms or tests on non-slot
  expressions;
- **contexts**: input contexts are atomic; reply values enter only through
  shapes;
- the existing `Skel` request nodes (`req`, `req2`, `reqS`) keep their dedicated
  proofs; they are not rerouted through this interface.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation HasType Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "GT" => GTree G gsrc gtrg K P src trg a₀
local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Typed reindexing of a continuation**: a shape's opening runs the
continuation at the shape's value. -/
theorem trun_shape_open (δ : Code Σ' → Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α}
    (s : Shape R) {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ' : BoundEnv (CVal α Σ') (s.extend Δ).2) (ρ : BoundEnv (CVal α Σ') Δ)
    (agree : ∀ i, HEq (ρ' ((s.weaken Δ).toFun i)) (ρ i)) :
    trun δ dopen ρ' =
      trun δ dk (ρ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval ρ')) :=
  PreTestProofs.trun_open_agree δ s dk dopen ρ' ρ agree

/-- **Exchange cancellation at every reply.** -/
theorem request_cancel_reply (δ : Code Σ' → Bool) (k : K) (p q : P k) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (v : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : Derivation Σ' Γ₀ (Γ.snoc (trg k)) b' A)
    (ρ : BoundEnv (CVal α Σ') Γ)
    (h : Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k p : Σ')) v.derivation) db) ρ) ⊆
      Tagged.outcomes (trun δ (.let₁ (.op (f := (TSig.eprim k q : Σ')) v.derivation) db') ρ))
    (y : CVal α Σ' (trg k)) :
    Tagged.outcomes (trun δ db (ρ.snoc y)) ⊆ Tagged.outcomes (trun δ db' (ρ.snoc y)) :=
  PreTestProofs.request_cancel_reply δ k p q v db db' ρ h y

/-- **Reassembly under one request**, from one refinement per reply shape. -/
theorem request_reassemble (k : K) {p q : P k} (hpq : p ≤ q) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (v : Free Σ' false Γ (src k)) {b b' : Tm Empty Σ' (n + 1)} {A : Ty α}
    (db : HasType Σ' Γ₀ (Γ.snoc (trg k)) b A) (db' : HasType Σ' Γ₀ (Γ.snoc (trg k)) b' A)
    (h : ∀ s : Shape (trg k),
      Refinement TEff.pure Γ₀ Q (s.extend Γ).2 (s.open Γ b) (s.open Γ b') A) :
    Refinement TEff.pure Γ₀ Q Γ (.let₁ (.op (TSig.eprim k p : Σ') v.term) b)
      (.let₁ (.op (TSig.eprim k q : Σ') v.term) b') A :=
  PreTestProofs.request_reassemble k hpq v db db' h

/-- **Restricted iff for aligned request trees with per-shape continuations.** -/
theorem gtree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) {T U : GT Γ A}
    (hal : GTree.Aligned T U) (hT : T.Coherent) (hU : U.Coherent) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ U.termDer (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.gtree_refine hΓ hal hT hU⟩

/-- **Ordered strong Elgot conservativity for aligned request trees.** -/
theorem gtree_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    {T U : GT Γ A} (hal : GTree.Aligned T U) (hT : T.Coherent) (hU : U.Coherent) :
    Refinement TEff.pure Γ₀ Q Γ T.term U.term A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation T.termDer) (Morphism.CaseIter.derivation U.termDer) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.gtree_refine hΓ hal hT hU
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

/-- **A request tree against a test-free term.** -/
theorem gtree_term_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T : GT Γ A)
    (hT : T.Coherent) {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A) (ht : TFree t) :
    Refinement TEff.pure Γ₀ Q Γ T.term t A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ d (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.gtree_term_refine hΓ T hT d ht⟩

/-- **A test-free term against a request tree.** -/
theorem term_gtree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T : GT Γ A)
    (hT : T.Coherent) {t : Tm Empty Σ' n} (d : Derivation Σ' Γ₀ Γ t A) (ht : TFree t) :
    Refinement TEff.pure Γ₀ Q Γ t T.term A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ d (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ T.termDer (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.term_gtree_refine hΓ T hT d ht⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees

/-! # Readback of independent request/test trees

Scope: closed syntax over `PreTest.TSig`, an **atomic** bound context `Γ`, and two
terms, each given by its **own** request/test tree, a `Skel` read on its left
side only (`T.term true`, `U.term true`):
- requests `let x = r_p(v) in …` on a typed `PreProd` symbolic operand `v` (a
  slot, tuple, injection or pure generator application), with an atom reply,
  `let (y, z) = r_p(v) in …` with a reply that is a pair of atoms, or
  `case r_p(v) of inl y => … | inr z => …` with a reply that is a sum of atoms
  (one request, then one subtree per reply tag);
- tests `case test(x) of inl _ => … | inr _ => …` of an available atom slot of
  the test sort, an input or an earlier reply;
- leaves that are **symbolic values** (`VLeaf`): pure, test-free and
  request-free, built from variables, constructors and pure generators.

The two trees are independent: their tests may come in different orders,
appear on one side only, or be repeated; their requests need not be aligned in
advance. **`tree_iff`**: `T ⊑ U` exactly when, in every test model, the runs at
the canonical input codes are included; **`tree_iff_valid`**: exactly when
valid in the ordered strong Elgot class at `TEff.pure`.

Method (`PreTestProofs.tree_read`, by induction on the total size):
- **case insertion** (`case_insert`): `M ≡ case test(x) of inl _ => M | inr _ => M`,
  derivably, at any context, below any binders;
- whenever either tree exposes a test of a slot `x`, **both** trees are split on
  `x` by insertion and pruned of their repeated tests of `x` (`split_equiv`);
  the partial assignment of test answers is extended both ways, and the pruned
  branches are compared; untouched tests stay where they are;
- when neither tree exposes a test, both frontiers are requests or values. Two
  requests are **reflected**: the left request's pending tag occurs on the right
  only at the same key and the same symbolic operand (equal codes at a separated
  environment give equal symbolic values), with `p ≤ p'`. The key fixes the
  reply type, so nodes with different reply shapes never meet; the
  continuations are read at a fresh canonical reply code, at a pair of
  distinct fresh codes for a pair reply, and for a sum reply branch by branch,
  at `inl (input N)` and at `inr (input N)`. A request against a value contradicts
  the runs, and two values are read back by `PreProd`.

Coverage is exactly this restricted iff. Not covered: opaque or effectful
leaves and arbitrary effect schedules outside the tree's requests, replies
other than an atom, a pair of atoms or a sum of atoms, non-atomic contexts,
tests on non-slot expressions, and pure equations or orders. No term-level atom equality is used.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Equiv HasType Refinement Tm)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀

/-- **Case insertion**: a term is a case on a pure test with itself in both
branches, derivably, at any context. -/
theorem case_insert {n : Nat} {Γ : BoundCtx (Ty α) n} {M : Tm Empty Σ' n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (hM : HasType Σ' Γ₀ Γ M A) :
    Equiv TEff.pure Γ₀ Γ M (.case (.op TSig.test (.bv x)) M.lift M.lift) A :=
  PreTestProofs.case_insert x hx hM

/-- **Splitting a tree on a slot**: inserting a test of `x` and pruning its
repeated tests, derivably. -/
theorem split_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (S : SK Γ A) :
    Equiv TEff.pure Γ₀ Γ (S.term true)
      ((Skel.test x hx (S.pruneSlot x true) (S.pruneSlot x false)).term true) A :=
  PreTestProofs.split_equiv x hx S

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- **Restricted iff for independent request/test trees.** -/
theorem tree_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (T U : SK Γ A)
    (vT : T.VLeaf) (vU : U.VLeaf) :
    Refinement TEff.pure Γ₀ Q Γ (T.term true) (U.term true) A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (T.termDer true) (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ (U.termDer true) (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, PreTestProofs.tree_refine hΓ T U vT vU⟩

/-- **Ordered strong Elgot conservativity for independent request/test trees.** -/
theorem tree_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (T U : SK Γ A) (vT : T.VLeaf) (vU : U.VLeaf) :
    Refinement TEff.pure Γ₀ Q Γ (T.term true) (U.term true) A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation (T.termDer true))
        (Morphism.CaseIter.derivation (U.termDer true)) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => PreTestProofs.tree_refine hΓ T U vT vU
      (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

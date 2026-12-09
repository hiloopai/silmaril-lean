module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SkelRead

/-! # Readback of a common skeleton of requests and tests

Scope: closed syntax over `PreTest.TSig`, an **atomic** bound context `Γ`, and two
terms with a common skeleton `S : Skel Γ A` (`S.left`, `S.right`):
- requests with the same key `k` and symbolic operand `v` (a typed `PreProd`
  symbolic value), and possibly different ordered labels `p` (left) and `q`
  (right); the reply is an atom (`trg k = a`, `Skel.req`), bound as a new
  slot, a pair of atoms (`trg k = a × b`, `Skel.req2`), bound by
  `let (y, z) = r(v) in …` as two new slots, or a sum of atoms
  (`trg k = a + b`, `Skel.reqS`), normalized to **one** request followed by a
  case on its reply, `case r(v) of inl y => L | inr z => R`, each branch
  binding its payload as a new slot (the summands may have different atom
  sorts);
- tests `case test(x) of inl _ => L | inr _ => R` of any available atom slot of
  the test sort: an input, **or the reply of any earlier request**. Tests and
  requests interleave in any finite pattern; a test decides which later
  requests run; the same slot may be tested again anywhere below;
- test-free leaves, typed, compared by `PreProd`.

**`skel_iff`**: `S.left ⊑ S.right` exactly when, in every test model `δ`, the
runs at the canonical input codes are included; **`skel_iff_valid`**: exactly
when valid in the ordered strong Elgot class at `TEff.pure`.

Method (`skel_read`, along a partial assignment `π` of test answers on codes):
- a **repeated** test follows its known branch: at a fresh test of `x`, the
  branches are pruned of every later test of `x` (`test_prune`, derivable from
  `branch_known` and case and `let` beta). The inconsistent repeated branches
  are removed syntactically, so they are never compared;
- a **fresh** test splits: for each answer `b`, the models consistent with
  `π[x ↦ b]` run branch `b`; a consistent partial assignment extends to a total
  test model (`π` extended by `false`);
- at a request, the tag gives `p ≤ q`, and reply reflection reads the
  continuation at a **fresh canonical reply code** `input N` (for a pair reply,
  the pair `(input N, input (N + 1))`; for a sum reply, each branch at its own
  fresh tagged payload `inl (input N)` or `inr (input N)`), beyond every code
  used so far, with de Bruijn lifts tracked by the skeleton;
- at a leaf, `PreProd`'s readback at the separated environment.

Soundness covers every test model and every reply, including replies whose code
coincides with an input or an earlier reply, pair replies whose two
components coincide, and sum payloads that alias earlier codes; readback only
uses fresh replies.

Not covered: terms without a common skeleton (different request or test orders,
tests on non-variable arguments), replies other than an atom, a pair of atoms
or a sum of atoms (unit, nested products or sums), non-atomic contexts, and
pure equations or orders. No term-level equality of atoms is used.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "SK" => Skel G gsrc gtrg K P src trg a₀

/-- **Pruning both branches of a test**, derivably: inside the branches of a test
of `x`, every later test of `x` takes its known branch. -/
theorem test_prune {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (x : Fin n)
    (hx : Γ.get x = .base a₀) (L R : SK Γ A) (s : Bool) :
    Equiv TEff.pure Γ₀ Γ ((Skel.test x hx L R).term s)
      ((Skel.test x hx (L.pruneSlot x true) (R.pruneSlot x false)).term s) A :=
  PreTestProofs.test_prune x hx L R s

variable [∀ k, Preorder (P k)]

local notation "Q" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

/-- Equal leaves and ordered labels give refinement by congruence. -/
theorem skel_mono {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (S : SK Γ A) (h : S.Mono) :
    Refinement TEff.pure Γ₀ Q Γ S.left S.right A :=
  PreTestProofs.skel_mono S h

/-- **Readback of a common skeleton** at the canonical input codes. -/
theorem skel_refine {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (S : SK Γ A)
    (h : ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (S.termDer true) (codeEnv hΓ)) ⊆
      Tagged.outcomes (trun δ (S.termDer false) (codeEnv hΓ))) :
    Refinement TEff.pure Γ₀ Q Γ S.left S.right A :=
  PreTestProofs.skel_refine hΓ S h

/-- **Restricted iff for common skeletons**: refinement is inclusion of runs in
every test model at the canonical input codes. -/
theorem skel_iff {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ) (S : SK Γ A) :
    Refinement TEff.pure Γ₀ Q Γ S.left S.right A ↔
      ∀ δ : Code Σ' → Bool, Tagged.outcomes (trun δ (S.termDer true) (codeEnv hΓ)) ⊆
        Tagged.outcomes (trun δ (S.termDer false) (codeEnv hΓ)) :=
  ⟨fun h δ => trun_le_of_refinement δ _ _ h _, skel_refine hΓ S⟩

/-- **Ordered strong Elgot conservativity for common skeletons.** -/
theorem skel_iff_valid {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (hΓ : Atomic Γ)
    (S : SK Γ A) :
    Refinement TEff.pure Γ₀ Q Γ S.left S.right A ↔
      OrderedLocallySmallValidity TEff.pure
        (Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
          (src := src) (trg := trg) (a₀ := a₀)))
        (Morphism.CaseIter.derivation (S.termDer true))
        (Morphism.CaseIter.derivation (S.termDer false)) :=
  ⟨fun h => Ordered.valid_of_refinement TEff.pure h _ _,
    fun hv => skel_refine hΓ S (fun δ => PreTestProofs.trun_le_of_valid δ _ _ hv _)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

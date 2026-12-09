module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Trees
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BranchExample

/-! # Proofs: independent request/test trees -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestBranchExample (Sig Δ₁ Δ₁_atomic r req_ok req_err)
open PreTestSkelExample (SK Γ₁ lf)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₁

/-- Splitting `ax` on `x` gives `xa`: the two test orders are derivably equal. -/
theorem body_perm : Equiv TEff.pure Γ₀ Γ₁ (bodyAX.term true) (bodyXA.term true) N := by
  have h := split_equiv (Γ := Γ₁) 0 rfl bodyAX
  have e : (Skel.test 0 rfl (bodyAX.pruneSlot 0 true) (bodyAX.pruneSlot 0 false) : SK Γ₁) =
      bodyXA := by
    simp [bodyAX, bodyXA, Skel.pruneSlot, lf]
  rw [e] at h
  exact h

/-- **Test-order permutation**: `xa l ⊑ ax l'` exactly when `l ≤ l'`. -/
theorem perm_iff_proof (l l' : Lv) : Ref ((xa l).term true) ((ax l').term true) N ↔ l ≤ l' := by
  constructor
  · intro h
    have hm := PreTest.trun_le_of_refinement (fun _ => true) ((xa l).termDer true)
      ((ax l').termDer true) h (codeEnv Δ₁_atomic)
    exact PreTestProofs.trun_tag _ () l l' 0 rfl (bodyXA.termDer true) (bodyAX.termDer true) _ hm
  · intro hl
    have hv : HasType Sig Γ₀ Δ₁ (.bv 0) N := .bv
    have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l : Sig)) hv
    have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l' : Sig)) hv
    exact (Refinement.let₁ (Refinement.refl hp) (Refinement.equiv body_perm.symm)).trans
      (Refinement.let₁ (.primitive (Or.inl ⟨(), l, l', .bv 0, hl, rfl, rfl⟩) hp hq)
        (Refinement.refl (bodyAX.termDer true).toHasType))

/-- **A one-sided redundant test is removed**, derivably. -/
theorem red_proof (l : Lv) : Equiv TEff.pure Γ₀ Δ₁ ((red l).term true) ((plain l).term true) N := by
  have h := test_prune (Γ := Γ₁) 0 rfl (.test 0 rfl (second l) (lf 1 1 rfl rfl)) (lf 0 0 rfl rfl) true
  have e : (Skel.test 0 rfl ((Skel.test 0 rfl (second l) (lf 1 1 rfl rfl) : SK Γ₁).pruneSlot 0 true)
      ((lf 0 0 rfl rfl : SK Γ₁).pruneSlot 0 false) : SK Γ₁) = plainBody l := by
    simp [plainBody, second, Skel.pruneSlot, lf]
  rw [e] at h
  have hv : HasType Sig Γ₀ Δ₁ (.bv 0) N := .bv
  exact .let₁ (.refl (.op (f := (TSig.eprim () l : Sig)) hv)) h

/-- `red l` completes `r(a)` with any reply `y` and leaves `r(y)` pending. -/
theorem red_mem (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₁) (y : Code Sig) :
    (Except.error ⟨r l, y⟩, FreeMonoid.of (⟨r l, ρ 0, y⟩ : CEvent Unit Sig) * 1) ∈
      Tagged.outcomes (trun (fun _ => true) ((red l).termDer true) ρ) := by
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) ((redBody l).termDer true)) ρ)
  rw [PreTestProofs.trun_request, Tagged.mem_bind]
  refine .inr ⟨y, _, 1, req_ok l (ρ 0) y, ?_, rfl⟩
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer true) _)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer true) _)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) ((lf 0 0 rfl rfl : SK PreTestSkelExample.Γ₂).termDer true)) _)
  rw [PreTestProofs.trun_request, Tagged.mem_bind]
  exact .inl ⟨_, rfl, req_err l y⟩

/-- **The reachable request still prevents a wrong refinement**: dropping it,
`red l ⋢ drop l`. -/
theorem red_drop_proof (l : Lv) : ¬ Ref ((red l).term true) ((drop l).term true) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δ₁_atomic
  have hm := PreTest.trun_le_of_refinement (fun _ => true) ((red l).termDer true)
    ((drop l).termDer true) h ρ (red_mem l ρ (Code.input 1))
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) (dropBody.termDer true)) ρ) at hm
  rw [PreTestProofs.trun_request, Tagged.mem_bind] at hm
  rcases hm with ⟨c, _, hmem⟩ | ⟨x, u, v, _, hv, _⟩
  · have := (PreProdProofs.oeval_error hmem).1
    simp at this
  · change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer true) _) at hv
    rw [PreTestProofs.trun_test] at hv
    simp only [ite_true] at hv
    change _ ∈ Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Γ₁) 0 rfl) _) at hv
    rw [PreTestProofs.trun_var] at hv
    cases (mem_pure.mp hv).1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestTreeExample

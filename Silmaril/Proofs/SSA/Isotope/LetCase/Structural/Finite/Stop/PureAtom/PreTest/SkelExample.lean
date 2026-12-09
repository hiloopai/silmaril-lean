module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Skel.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SkelRead
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BranchExample

/-! # Proofs: a skeleton with a test on a later reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreGenExample (Lv N)
open PreTestBranchExample (Sig Δ₁ Δ₁_atomic r req_ok req_ok_inv of_mul_inj reply_eq)
open MixedProofs (mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δ₁

/-- Pruning the repeated test of `x` removes the unreachable leaf. -/
theorem skel_pruned (l₁ l₁' l₂ l₂' : Lv) (inner : SK Γ₂) (s : Bool) :
    Equiv TEff.pure Γ₀ Δ₁ ((skel l₁ l₁' l₂ l₂' inner).term s)
      ((Skel.req () l₁ l₁' (.var 0 () rfl) () rfl (.test 0 rfl
        ((Skel.req () l₂ l₂' (.var 0 () rfl) () rfl inner).pruneSlot 0 true)
        ((lf 0 0 rfl rfl : SK Γ₁).pruneSlot 0 false)) : SK Δ₁).term s) N := by
  have hv : HasType Sig Γ₀ Δ₁ (.bv 0) N := .bv
  exact .let₁ (.refl (.op (f := r (bif s then l₁ else l₁')) hv))
    (test_prune (Γ := Γ₁) 0 rfl (Skel.req () l₂ l₂' (.var 0 () rfl) () rfl inner : SK Γ₁) (lf 0 0 rfl rfl) s)

/-- **The unreachable branch is not compared**: with ordered labels, the left term
refines the right one, although the unreachable leaves `x` and `y` are unrelated. -/
theorem good_ref {l₁ l₁' l₂ l₂' : Lv} (h₁ : l₁ ≤ l₁') (h₂ : l₂ ≤ l₂') :
    Ref (skel l₁ l₁' l₂ l₂' good).left (skel l₁ l₁' l₂ l₂' good).right N := by
  have mono : (Skel.req () l₁ l₁' (.var 0 () rfl) () rfl (.test 0 rfl
      ((Skel.req () l₂ l₂' (.var 0 () rfl) () rfl good).pruneSlot 0 true)
      ((lf 0 0 rfl rfl : SK Γ₁).pruneSlot 0 false)) : SK Δ₁).Mono := by
    simp [Skel.Mono, Skel.pruneSlot, good, lf]
    exact ⟨h₁, h₂⟩
  exact (Refinement.equiv (skel_pruned l₁ l₁' l₂ l₂' good true)).trans
    ((skel_mono _ mono).trans (Refinement.equiv (skel_pruned l₁ l₁' l₂ l₂' good false).symm))

/-- **The first test decides whether the second request runs, and both labels
are read back**: `l₁ ≤ l₁'` from the first request, and `l₂ ≤ l₂'` from the second
one, run in the models answering `inl` at the first reply. -/
theorem good_le {l₁ l₁' l₂ l₂' : Lv}
    (h : Ref (skel l₁ l₁' l₂ l₂' good).left (skel l₁ l₁' l₂ l₂' good).right N) :
    l₁ ≤ l₁' ∧ l₂ ≤ l₂' := by
  have hr := (skel_iff Δ₁_atomic _).1 h (fun _ => true)
  refine ⟨PreTestProofs.trun_tag _ () l₁ l₁' 0 rfl ((body l₂ l₂' good).termDer true)
    ((body l₂ l₂' good).termDer false) _ hr, ?_⟩
  have c := PreTestProofs.trun_cancel _ () l₁ l₁' 0 rfl ((body l₂ l₂' good).termDer true)
    ((body l₂ l₂' good).termDer false) _ hr (Code.input 5 : Code Sig)
  change Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer true) _) ⊆
    Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer false) _) at c
  rw [PreTestProofs.trun_test, PreTestProofs.trun_test] at c
  simp only [ite_true] at c
  exact PreTestProofs.trun_tag _ () l₂ l₂' 0 rfl (good.termDer true) (good.termDer false) _ c

/-- In the model answering `inl` everywhere, with replies `x = input 7` and
`y = input 8`, the left term of `bad` returns `y`. -/
theorem bad_mem (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₁) :
    (Except.ok (Code.input 8 : Code Sig),
      FreeMonoid.of (⟨r l, ρ 0, Code.input 7⟩ : CEvent Unit Sig) *
        (FreeMonoid.of (⟨r l, Code.input 7, Code.input 8⟩ : CEvent Unit Sig) * 1)) ∈
      Tagged.outcomes (trun (fun _ => true) ((skel l l l l bad).termDer true) ρ) := by
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) ((body l l bad).termDer true)) ρ)
  rw [PreTestProofs.trun_request, Tagged.mem_bind]
  refine .inr ⟨Code.input 7, _, _, req_ok l (ρ 0) _, ?_, rfl⟩
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer true) _)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) (bad.termDer true)) _)
  rw [PreTestProofs.trun_request, Tagged.mem_bind]
  refine .inr ⟨Code.input 8, _, 1, req_ok l _ _, ?_, rfl⟩
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₂).termDer true) _)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 1 rfl _ _ : SK Γ₂).termDer true) _)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Γ₂) 0 rfl) _)
  rw [PreTestProofs.trun_var]
  exact mem_pure.mpr ⟨rfl, rfl⟩

/-- **A test of the second reply is meaningful**: `bad` does not refine, since on
the reachable path the left term returns `y` and the right term returns `x`. -/
theorem bad_not (l : Lv) : ¬ Ref (skel l l l l bad).left (skel l l l l bad).right N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δ₁_atomic
  have hm := PreTest.trun_le_of_refinement (fun _ => true) ((skel l l l l bad).termDer true)
    ((skel l l l l bad).termDer false) h ρ (bad_mem l ρ)
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 0 rfl)) ((body l l bad).termDer false)) ρ) at hm
  rw [PreTestProofs.trun_request, Tagged.mem_bind] at hm
  rcases hm with ⟨c, hc, _⟩ | ⟨x, u, v, hx, hv, huv⟩
  · cases hc
  · obtain ⟨p, rfl⟩ := req_ok_inv hx
    obtain ⟨e1, rfl⟩ := of_mul_inj huv
    obtain rfl := (reply_eq e1).symm
    change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₁).termDer false) _) at hv
    rw [PreTestProofs.trun_test] at hv
    simp only [ite_true] at hv
    change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
      (varDerivation 0 rfl)) (bad.termDer false)) _) at hv
    rw [PreTestProofs.trun_request, Tagged.mem_bind] at hv
    rcases hv with ⟨c, hc, _⟩ | ⟨y, u', v', hy, hp, huv'⟩
    · cases hc
    · obtain ⟨q, rfl⟩ := req_ok_inv hy
      change _ ∈ Tagged.outcomes (trun _ ((Skel.test 0 rfl _ _ : SK Γ₂).termDer false) _) at hp
      rw [PreTestProofs.trun_test] at hp
      simp only [ite_true] at hp
      change _ ∈ Tagged.outcomes (trun _ ((Skel.test 1 rfl _ _ : SK Γ₂).termDer false) _) at hp
      rw [PreTestProofs.trun_test] at hp
      simp only [ite_true] at hp
      change _ ∈ Tagged.outcomes (trun _ (varDerivation (Φ := Sig) (Δ := Γ₂) 1 rfl) _) at hp
      rw [PreTestProofs.trun_var] at hp
      obtain ⟨hr, _⟩ := mem_pure.mp hp
      cases Code.input.inj (Except.ok.inj hr)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSkelExample

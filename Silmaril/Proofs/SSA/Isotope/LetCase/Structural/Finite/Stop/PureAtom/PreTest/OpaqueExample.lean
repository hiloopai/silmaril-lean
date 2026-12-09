module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BranchExample

/-! # Proofs: an explicit post-test request against a buried request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreTest
open PreGenExample (Lv N)
open PreTestBranchExample (Sig r req_err trun_let trun_let_req)
open PreTestSkelExample (SK lf)
open PreProdProofs (oeval_error)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab

theorem Δab_atomic : Atomic Δab := fun i => ⟨(), by fin_cases i <;> rfl⟩

private theorem of_mul_ne_one₃ (e : CEvent Unit Sig) (w : FreeMonoid (CEvent Unit Sig)) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-- The explicit request's pending tag, on the code of `a`. -/
theorem post_tag (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    (Except.error ⟨r l, (ρ 1 : Code Sig)⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun (fun _ => true) ((post l).termDer true) ρ) := by
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 1 rfl _ _ : SK Δab).termDer true) ρ)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    (varDerivation 1 rfl)) ((lf 0 0 rfl rfl : SK (Δab.snoc N)).termDer true)) ρ)
  rw [PreTestProofs.trun_request, Tagged.mem_bind]
  exact .inl ⟨_, rfl, req_err l _⟩

/-- A request on a slot whose tag is the left tag has the same label bound and
the same operand code. -/
theorem tag_match {l l' : Lv} {x c : Code Sig}
    (hm : (Except.error ⟨r l, x⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes
      (Isotope.Semantics.InstructionModel.eval (testModel (fun _ => true)) (r l') c >>=
        fun y => (pure y : CObs Unit Sig (CVal Unit Sig N)))) :
    l ≤ l' ∧ x = c := by
  rcases Tagged.mem_bind.mp hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, _, huv⟩
  · obtain ⟨_, l'', hl'', hc⟩ := oeval_error hmem
    obtain ⟨hf, harg⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    obtain ⟨-, hll⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hll
    exact ⟨hl'', eq_of_heq harg⟩
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact absurd huv (of_mul_ne_one₃ e v)

/-- The run of the buried request: the alias is read, then the request. -/
theorem trun_buried (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    trun δ (dBuried l) ρ =
      (Isotope.Semantics.InstructionModel.eval (testModel δ) (r l) (ρ 1) >>=
        fun y => (pure y : CObs Unit Sig (CVal Unit Sig N))) := by
  rw [trun_let]
  erw [pure_bind]
  erw [trun_let_req δ l (.bv (ι := 0)) _ (ρ.snoc (A := N) (ρ 1)) (c := ρ 1) (by exact rfl)]
  rfl

theorem trun_onB (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    trun δ (dOnB l) ρ =
      (Isotope.Semantics.InstructionModel.eval (testModel δ) (r l) (ρ 0) >>=
        fun y => (pure y : CObs Unit Sig (CVal Unit Sig N))) := by
  erw [trun_let_req δ l (.bv (ι := 0)) _ ρ (c := ρ 0) (by exact rfl)]
  rfl

/-- **The explicit post-test request refines the buried one exactly when the
labels are ordered.** -/
theorem buried_iff_proof (l l' : Lv) : Ref ((post l).term true) (buried l') N ↔ l ≤ l' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δab_atomic
    have hm := PreTest.trun_le_of_refinement (fun _ => true) ((post l).termDer true)
      (dBuried l') h ρ (post_tag l ρ)
    rw [trun_buried] at hm
    exact (tag_match hm).1
  · intro hl
    have hM : HasType Sig Γ₀ Δab ((reqA l).term true) N := ((reqA l).termDer true).toHasType
    have ins := case_insert (Γ := Δab) 1 rfl hM
    have hv : HasType Sig Γ₀ Δab (.bv 1) N := .bv
    have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l : Sig)) hv
    have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l' : Sig)) hv
    have hb : HasType Sig Γ₀ (Δab.snoc N) (.let₁ (.op (r l') (.bv 0)) (.bv 0)) N := .let₁ (.op .bv) .bv
    have beta := Equiv.letBeta (pureEff := TEff.pure) .bv hv hb
    exact (Refinement.equiv ins.symm).trans
      ((Refinement.let₁ (.primitive (Or.inl ⟨(), l, l', .bv 1, hl, rfl, rfl⟩) hp hq)
        (Refinement.refl .bv)).trans (Refinement.equiv beta.symm))

/-- **A changed operand is rejected**: the explicit request is on `a`, the
buried one on `b`. -/
theorem onB_proof (l : Lv) : ¬ Ref ((post l).term true) (onB l) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δab_atomic
  have hm := PreTest.trun_le_of_refinement (fun _ => true) ((post l).termDer true)
    (dOnB l) h ρ (post_tag l ρ)
  rw [trun_onB] at hm
  have e := (tag_match hm).2
  have h1 := PureAtomProofs.codeEnv_var (Φ := Sig) Δab_atomic 1 (a := ()) rfl
  have h0 := PureAtomProofs.codeEnv_var (Φ := Sig) Δab_atomic 0 (a := ()) rfl
  have : (Code.input 1 : Code Sig) = Code.input 0 := h1.symm.trans (e.trans h0)
  cases Code.input.inj this

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestOpaqueExample

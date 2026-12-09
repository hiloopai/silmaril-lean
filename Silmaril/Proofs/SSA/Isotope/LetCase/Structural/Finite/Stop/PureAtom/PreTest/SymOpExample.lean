module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SymOp.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: requests on product operands -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample

open LocallyNameless (Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreTest
open PreGenExample (Lv N)
open PreProdProofs (oeval_error mem_oeval)
open MixedProofs (mem_pending)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Unit) (P := fun _ => Lv) (src := fun _ => Ty.product N N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab

theorem Δab_atomic : Atomic Δab := fun i => ⟨(), by fin_cases i <;> rfl⟩

private theorem of_mul_ne_one₄ (e : CEvent Unit Sig) (w : FreeMonoid (CEvent Unit Sig)) :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

/-- **The pair aliases are derivably removed.** -/
theorem buried_direct (l : Lv) : Equiv TEff.pure Γ₀ Δab (buried l) (direct l) N := by
  have hab : HasType Sig Γ₀ Δab (.pair (.bv 1) (.bv 0)) (.product N N) := .pair .bv .bv
  have hpab : Pure TEff.pure (Tm.pair (ν := Empty) (Φ := Sig) (n := 2) (.bv 1) (.bv 0)) := .pair .bv .bv
  have hc : HasType Sig Γ₀ ((Δab.snoc N).snoc N)
      (.let₁ (.op (r l) (.pair (.bv 1) (.bv 0))) (.bv 0)) N := .let₁ (.op (.pair .bv .bv)) .bv
  have hb : HasType Sig Γ₀ (Δab.snoc (.product N N))
      (.let₂ (.bv 0) (.let₁ (.op (r l) (.pair (.bv 1) (.bv 0))) (.bv 0))) N :=
    .let₂ .bv (.let₁ (.op (.pair .bv .bv)) .bv)
  have beta := Equiv.letBeta hpab hab hb
  have ha : HasType Sig Γ₀ Δab (.bv 1) N := .bv
  have hb' : HasType Sig Γ₀ Δab (.bv 0) N := .bv
  have step := Syntactic.OpenReflectionProofs.pair_subst TEff.pure ha hb' hc .bv .bv
  exact beta.trans step

/-- The explicit request's pending tag, on the code of `(a, b)`. -/
theorem post_tag (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    (Except.error ⟨r l, vab.eval ρ⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun (fun _ => true) ((post l).termDer true) ρ) := by
  change _ ∈ Tagged.outcomes (trun _ ((Skel.test 1 rfl _ _ : SK Δab).termDer true) ρ)
  rw [PreTestProofs.trun_test]
  simp only [ite_true]
  change _ ∈ Tagged.outcomes (trun _ (Derivation.let₁ (.op (f := (TSig.eprim () l : Sig))
    vab.derivation) (lfy.termDer true)) ρ)
  rw [PreTestProofs.trun_requestF, Tagged.mem_bind]
  exact .inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩⟩

/-- A request whose tag matches the left tag has an ordered label and the same
operand code. -/
theorem tag_match {l l' : Lv} {x c : CVal Unit Sig (.product N N)} {B : Type}
    {F : CVal Unit Sig N → CObs Unit Sig B}
    (hm : (Except.error ⟨r l, x⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes
      (Isotope.Semantics.InstructionModel.eval
        (PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
          (K := Unit ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => .product N N))
          (trg := ttrg (fun _ => N))) (r l') c >>= F)) :
    l ≤ l' ∧ x = c := by
  rcases Tagged.mem_bind.mp hm with ⟨t, ht, hmem⟩ | ⟨y, u, v, hy, _, huv⟩
  · obtain ⟨_, l'', hl'', hc⟩ := oeval_error hmem
    obtain ⟨hf, harg⟩ := CCall.mk.inj ((Except.error.inj ht).trans hc)
    obtain ⟨-, hll⟩ := PrSig.prim.inj hf
    obtain rfl := eq_of_heq hll
    exact ⟨hl'', eq_of_heq harg⟩
  · obtain ⟨e, rfl⟩ := PreProdProofs.oeval_ok hy
    exact absurd huv (of_mul_ne_one₄ e v)

/-- **The explicit request on `(a, b)` refines the request hidden behind pair
aliases exactly when the labels are ordered.** -/
theorem buried_iff_proof (l l' : Lv) : Ref ((post l).term true) (buried l') N ↔ l ≤ l' := by
  constructor
  · intro h
    let ρ := codeEnv (Φ := Sig) Δab_atomic
    have hm := PreTest.trun_le_of_refinement (fun _ => true) ((post l).termDer true)
      (dBuried l') h ρ (post_tag l ρ)
    rw [PreTestProofs.trun_of_abortEquiv _ (dBuried l') (dDirect l')
      (.equiv (buried_direct l')) ρ, PreTestProofs.trun_requestF] at hm
    exact (tag_match hm).1
  · intro hl
    have hM : HasType Sig Γ₀ Δab ((reqP l).term true) N := ((reqP l).termDer true).toHasType
    have ins := case_insert (Γ := Δab) 1 rfl hM
    have hv : HasType Sig Γ₀ Δab vab.term (.product N N) := vab.derivation.toHasType
    have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l : Sig)) hv
    have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim () l' : Sig)) hv
    exact (Refinement.equiv ins.symm).trans
      ((Refinement.let₁ (.primitive (Or.inl ⟨(), l, l', vab.term, hl, rfl, rfl⟩) hp hq)
        (Refinement.refl .bv)).trans (Refinement.equiv (buried_direct l').symm))

/-- **A swapped operand is rejected**: `(b, a)` instead of `(a, b)`. -/
theorem swapped_proof (l : Lv) : ¬ Ref ((post l).term true) (swapped l) N := by
  intro h
  let ρ := codeEnv (Φ := Sig) Δab_atomic
  have hm := PreTest.trun_le_of_refinement (fun _ => true) ((post l).termDer true)
    (dSwapped l) h ρ (post_tag l ρ)
  rw [PreTestProofs.trun_requestF] at hm
  have e := congrArg Prod.fst (tag_match hm).2
  have h1 := PureAtomProofs.codeEnv_var (Φ := Sig) Δab_atomic 1 (a := ()) rfl
  have h0 := PureAtomProofs.codeEnv_var (Φ := Sig) Δab_atomic 0 (a := ()) rfl
  have : (Code.input 1 : Code Sig) = Code.input 0 := h1.symm.trans (e.trans h0)
  cases Code.input.inj this

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSymOpExample

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree

/-! # Proofs: tests on a pure generator's result -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample

open LocallyNameless (Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreTest
open PreProd (PrSig)
open PreGenExample (Lv N)
open PreProdProofs (mem_oeval)
open MixedProofs (mem_pending mem_pure)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N) (gtrg := fun _ => PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δab
local notation "OM" => PreProd.ocodeModel (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool ⊕ Unit) (P := TP (fun _ => Lv)) (src := tsrc () (fun _ => N))
  (trg := ttrg (fun _ => N))

theorem Δab_atomic : Atomic Δab := fun i => ⟨(), by fin_cases i <;> rfl⟩

theorem keyed_tl (e : Free Sig false Δab N) (l : Lv) : (keyed e l).TLeaves :=
  ⟨⟨⟨rfl, PreTestProofs.free_tfree va⟩, trivial⟩, trivial⟩

/-! ## Repeated and bound generator results share a test answer -/

/-- **Repeated syntactically equal generator results share a test answer**,
derivably: the inner `test(g(a))` resolves to the outer branch. -/
theorem rep_equiv_proof (l : Lv) : Equiv TEff.pure Γ₀ Δab (rep l).term (one l).term N := by
  have h := KTree.test_prune ga (.test ga (sA l) retB) retA
  have hp : (KTree.test ga (sA l) retB).prune ga true = sA l := by simp [KTree.prune]
  have hq : (retA : KT Δab).prune ga false = retA := rfl
  rw [hp, hq] at h
  exact h

/-- **Binding and testing a generator's result** is testing the symbolic key
`g(a)`, derivably (let beta on the pure call). -/
theorem bound_equiv_proof (l : Lv) : Equiv TEff.pure Γ₀ Δab (bound l) (one l).term N := by
  have hg : HasType Sig Γ₀ Δab (Tm.op (PrSig.gen () : Sig) (.bv 1)) N := ga.derivation.toHasType
  have hb : HasType Sig Γ₀ (Δab.snoc N)
      (.case (.op TSig.test (.bv 0)) (.let₁ (.op (TSig.eprim false l) (.bv 3)) (.bv 0)) (.bv 3)) N :=
    .case (A := .unit) (B := .unit) (.op (f := (TSig.test : Sig)) .bv)
      (.let₁ (.op (f := (TSig.eprim false l : Sig)) .bv) .bv) .bv
  exact Equiv.letBeta (pureEff := TEff.pure) (PreTestProofs.free_pureT ga) hg hb

/-! ## Runs -/

theorem trun_sA (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    trun δ (sA l).termDer ρ =
      (Isotope.Semantics.InstructionModel.eval OM (TSig.eprim false l : Sig) (va.eval ρ) >>=
        fun y => trun δ (varDerivation (Φ := Sig) (Δ := Δab.snoc N) 0 rfl) (ρ.snoc y)) :=
  PreTestProofs.trun_requestF δ false l va _ ρ

theorem own_tag (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    (Except.error ⟨(TSig.eprim false l : Sig), va.eval ρ⟩, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (trun δ (sA l).termDer ρ) := by
  rw [trun_sA]
  exact Tagged.mem_bind.mpr (.inl ⟨_, rfl, mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr
    (.inl ⟨rfl, rfl⟩)⟩⟩)

theorem retA_run (δ : Code Sig → Bool) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    trun δ (retA : KT Δab).termDer ρ = pure (cast rfl (ρ 1)) :=
  PreTestProofs.trun_var δ 1 rfl ρ

/-- A request leaf is never a pure leaf. -/
theorem sA_not_retA (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δab) :
    ¬ Tagged.outcomes (trun δ (sA l).termDer ρ) ⊆ Tagged.outcomes (trun δ (retA : KT Δab).termDer ρ) :=
  fun h => by
    have := h (own_tag δ l ρ)
    rw [retA_run, mem_pure] at this
    cases this.1

/-- Two keys whose codes the model answers differently are not identified. -/
theorem keys_apart {e e' : Free Sig false Δab N} (l l' : Lv) (δ : Code Sig → Bool)
    (he : δ (e.eval (codeEnv Δab_atomic)) = true) (he' : δ (e'.eval (codeEnv Δab_atomic)) = false) :
    ¬ Ref (keyed e l).term (keyed e' l').term N := fun h => by
  have hs := trun_le_of_refinement δ (keyed e l).termDer (keyed e' l').termDer h (codeEnv Δab_atomic)
  rw [KTree.trun_test, KTree.trun_test, he, he'] at hs
  simp only [ite_true, Bool.false_eq_true, ite_false] at hs
  exact sA_not_retA δ l (codeEnv Δab_atomic) (fun x hx => by
    obtain ⟨r, w⟩ := x
    have := hs hx
    rw [retA_run, mem_pure] at this ⊢
    exact this)

/-! ## Distinct symbolic keys are not identified -/

/-- **A different operand is not identified**: `g(a)` against `g(b)`. -/
theorem ga_gb_not_proof (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed gb l').term N :=
  keys_apart l l' (fun c => match c with | .app _ (.input 1) => true | _ => false) rfl rfl

/-- **A generator result is not its operand**: `g(a)` against the slot `a`. -/
theorem ga_a_not_proof (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed va l').term N :=
  keys_apart l l' (fun c => match c with | .app _ _ => true | _ => false) rfl rfl

/-- **A nested application is a different result**: `g(a)` against `g(g(a))`. -/
theorem ga_gga_not_proof (l l' : Lv) : ¬ Ref (keyed ga l).term (keyed gga l').term N :=
  keys_apart l l' (fun c => match c with | .app _ (.input _) => true | _ => false) rfl rfl

/-! ## Accepted comparisons -/

theorem sA_ref {l l' : Lv} (hl : l ≤ l') : Ref (sA l).term (sA l').term N := by
  have hv : HasType Sig Γ₀ Δab va.term N := va.derivation.toHasType
  have hp := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false l : Sig)) hv
  have hq := HasType.op (Φ := Sig) (Γ := Γ₀) (f := (TSig.eprim false l' : Sig)) hv
  exact Refinement.let₁ (.primitive (Or.inl ⟨false, l, l', va.term, hl, rfl, rfl⟩) hp hq)
    (Refinement.refl .bv)

/-- **The labels of a request below a generator test**, by `ktree_iff`. -/
theorem keyed_iff_proof (l l' : Lv) : Ref (keyed ga l).term (keyed ga l').term N ↔ l ≤ l' := by
  constructor
  · intro h
    have hs := trun_le_of_refinement (fun _ => true) (keyed ga l).termDer (keyed ga l').termDer h
      (codeEnv Δab_atomic)
    rw [KTree.trun_test, KTree.trun_test] at hs
    simp only [ite_true] at hs
    have ht := hs (own_tag _ l _)
    rw [trun_sA] at ht
    exact (PreTestProofs.tag_same (G := Unit) (gsrc := fun _ => N) (gtrg := fun _ => PreProd.PTy.atom ())
      (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := fun _ => N) (a₀ := ()) ht).1
  · intro hl
    refine (ktree_iff Δab_atomic (keyed ga l) (keyed ga l') (keyed_tl ga l) (keyed_tl ga l')).mpr
      (fun δ => ?_)
    rw [KTree.trun_test, KTree.trun_test]
    split_ifs
    · exact trun_le_of_refinement δ _ _ (sA_ref hl) _
    · exact fun _ h => h

/-- The repeated test against the single test, in both directions. -/
theorem rep_one_iff_proof (l l' : Lv) :
    (Ref (rep l).term (one l').term N ↔ l ≤ l') ∧ (Ref (one l).term (rep l').term N ↔ l ≤ l') :=
  ⟨⟨fun h => (keyed_iff_proof l l').mp ((Refinement.equiv (rep_equiv_proof l).symm).trans h),
      fun h => (Refinement.equiv (rep_equiv_proof l)).trans ((keyed_iff_proof l l').mpr h)⟩,
    ⟨fun h => (keyed_iff_proof l l').mp (h.trans (Refinement.equiv (rep_equiv_proof l'))),
      fun h => ((keyed_iff_proof l l').mpr h).trans (Refinement.equiv (rep_equiv_proof l').symm)⟩⟩

/-- The bound generator result against the symbolic key. -/
theorem bound_iff_proof (l l' : Lv) : Ref (bound l) (one l').term N ↔ l ≤ l' :=
  ⟨fun h => (keyed_iff_proof l l').mp ((Refinement.equiv (bound_equiv_proof l).symm).trans h),
    fun h => (Refinement.equiv (bound_equiv_proof l)).trans ((keyed_iff_proof l l').mpr h)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeExample

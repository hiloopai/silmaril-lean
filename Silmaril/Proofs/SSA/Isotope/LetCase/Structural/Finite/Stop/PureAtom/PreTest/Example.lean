module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Valid

/-! # Proofs: a pure test on two input atoms

In the test model `δ`, a case on `test(z)` takes the left branch exactly when `δ`
holds at the code of `z`. A repeated test of the same atom, also below a request
binder, gets the same answer.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample

open LocallyNameless (Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreTest
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (tTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => Ty.unit) (a₀ := ()))
local notation "Ref" => Refinement TEff.pure Γ₀ Q Δ₂
local notation "M" => PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit ⊕ Unit) (P := TP (fun _ => Lv))
  (src := tsrc () (fun _ => N)) (trg := ttrg (fun _ => Ty.unit))

/-- A case on a test runs the branch selected by `δ` at the tested code. -/
theorem case_test (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} {e : Tm Empty Sig n}
    {l r : Tm Empty Sig (n + 1)} {A : Ty Unit} (dx : Derivation Sig Γ₀ β e (.base ()))
    (dl : Derivation Sig Γ₀ (β.snoc .unit) l A) (dr : Derivation Sig Γ₀ (β.snoc .unit) r A)
    (ρ : BoundEnv (CVal Unit Sig) β) {c : Code Sig} (hc : trun δ dx ρ = pure c) :
    trun δ (.case (.op (f := tOp) dx) dl dr) ρ =
      if δ c then trun δ dl (ρ.snoc PUnit.unit) else trun δ dr (ρ.snoc PUnit.unit) := by
  unfold trun at hc ⊢
  simp only [LocallyNameless.Derivation.denote]
  rw [hc, pure_bind]
  change (testModel δ).eval tOp c >>= _ = _
  rw [PreTestProofs.tag_eval_test]
  cases δ c
  · simp only [pure_bind]; rfl
  · simp only [pure_bind]; rfl

/-- A request runs as in the request model. -/
theorem op_req (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} {e : Tm Empty Sig n}
    (l : Lv) (dx : Derivation Sig Γ₀ β e (.base ())) (ρ : BoundEnv (CVal Unit Sig) β) {c : Code Sig}
    (hc : trun δ dx ρ = pure c) :
    trun δ (.op (f := req l) dx) ρ = Isotope.Semantics.InstructionModel.eval M (req l) c := by
  change trun δ dx ρ >>= _ = _
  rw [hc, pure_bind]
  rfl

theorem trun_let (δ : Code Sig → Bool) {n : Nat} {β : BoundCtx (Ty Unit) n} {a : Tm Empty Sig n}
    {b : Tm Empty Sig (n + 1)} {A B : Ty Unit} (da : Derivation Sig Γ₀ β a A)
    (db : Derivation Sig Γ₀ (β.snoc A) b B) (ρ : BoundEnv (CVal Unit Sig) β) :
    trun δ (.let₁ da db) ρ = (trun δ da ρ >>= fun x => trun δ db (ρ.snoc x)) :=
  rfl

/-- **The repeated test is resolved**: below the request, `x` is tested again and
gets the same answer. -/
theorem trun_rep (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun δ (dRep l) ρ = trun δ (dOnce l) ρ := by
  rw [case_test δ (.bv (ι := 1)) _ _ ρ rfl, case_test δ (.bv (ι := 1)) _ _ ρ rfl]
  by_cases h : δ (ρ 1)
  · simp only [h, ite_true]
    rw [trun_let, trun_let]
    congr 1
    funext y
    refine (case_test δ _ _ _ _ (c := ρ 1) (by exact rfl)).trans ?_
    simp only [h, ite_true]
    exact (op_req δ l _ _ (c := ρ 1) (by exact rfl)).trans
      (op_req δ l _ _ (c := ρ 1) (by exact rfl)).symm
  · simp only [h]
    rfl

/-- **A pure test commutes with a request**: testing after the request is testing
before it, with the request in both branches. -/
theorem trun_after (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    trun δ (dAfter l) ρ = trun δ (dBefore l) ρ := by
  rw [trun_let, case_test δ (.bv (ι := 1)) _ _ ρ rfl]
  by_cases h : δ (ρ 1)
  · simp only [h, ite_true]
    rw [trun_let]
    congr 1
    funext y
    refine (case_test δ _ _ _ _ (c := ρ 1) (by exact rfl)).trans ?_
    simp only [h, ite_true]
    exact (op_req δ l _ _ (c := ρ 1) (by exact rfl)).trans
      (op_req δ l _ _ (c := ρ 1) (by exact rfl)).symm
  · simp only [h]
    rw [trun_let]
    congr 1
    funext y
    refine (case_test δ _ _ _ _ (c := ρ 1) (by exact rfl)).trans ?_
    simp only [h]
    rfl

theorem Δ₂_atomic : Atomic Δ₂ := fun i => ⟨(), Δ₂_get i⟩

theorem nodup_S₂ : S₂.Nodup := by decide

theorem S₂_slots : ∀ j ∈ S₂, Δ₂.get j = .base () := fun j _ => Δ₂_get j

theorem args_use (l : Lv) (z : Fin 2) : TArgs S₂ (use l z) := by
  fin_cases z <;> simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

theorem args_rep (l : Lv) : TArgs S₂ (rep l) := by
  simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

theorem args_once (l : Lv) : TArgs S₂ (once l) := by
  simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

theorem args_after (l : Lv) : TArgs S₂ (after l) := by
  simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

theorem args_before (l : Lv) : TArgs S₂ (before l) := by
  simp [TArgs, dAbs, testOp, TFree, isTest, posProj, PreEnum.fstT]

/-- The run of `use l z` at the canonical codes. -/
theorem trun_use (δ : Code Sig → Bool) (l : Lv) (z : Fin 2) :
    trun δ (dUse l z) (codeEnv Δ₂_atomic) =
      if δ (Code.input z.val) then Isotope.Semantics.InstructionModel.eval M (req l)
        (Code.input z.val) else pure PUnit.unit := by
  have hz := PureAtomProofs.codeEnv_var (Φ := Sig) Δ₂_atomic z (Δ₂_get z)
  rw [case_test δ _ _ _ _ (c := Code.input z.val)
    (by rw [PreTestProofs.trun_var, hz])]
  by_cases h : δ (Code.input z.val)
  · simp only [h, ite_true]
    exact op_req δ l _ _ (by rw [PreTestProofs.trun_var]; exact congrArg pure hz)
  · simp only [h]
    rfl

/-- **Distinct atom operands are separated**: the model answering `inl` exactly
at the code of `x` runs `lo(x)` on `use lo x` but returns at once on `use hi y`. -/
theorem distinct_proof : ¬ Ref (use .lo ix) (use .hi iy) Ty.unit := by
  intro h
  let δ : Code Sig → Bool := fun c => match c with
    | .input 1 => true
    | _ => false
  have hm := PreTest.trun_le_of_refinement δ (dUse .lo ix) (dUse .hi iy) h (codeEnv Δ₂_atomic)
  rw [trun_use, trun_use] at hm
  have hx : δ (Code.input (ix : Fin 2).val) = true := rfl
  have hy : δ (Code.input (iy : Fin 2).val) = false := rfl
  rw [hx, hy] at hm
  simp only [ite_true] at hm
  have := hm (mem_oeval.mpr ⟨.lo, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩)
  cases (mem_pure.mp this).1

/-- With `x` tested `inl`, `once l` completes its first request and leaves the
second one pending. -/
theorem once_run_mem (δ : Code Sig → Bool) (l : Lv) (ρ : BoundEnv (CVal Unit Sig) Δ₂)
    (h : δ (ρ 1) = true) :
    (Except.error ⟨(req l : Sig), (ρ 1 : Code Sig)⟩,
      FreeMonoid.of (⟨(req l : Sig), (ρ 1 : Code Sig), PUnit.unit⟩ : CEvent Unit Sig) * 1) ∈
      Tagged.outcomes (trun δ (dOnce l) ρ) := by
  rw [case_test δ (.bv (ι := 1)) _ _ ρ rfl]
  simp only [h, ite_true]
  rw [trun_let, Tagged.mem_bind]
  refine .inr ⟨PUnit.unit, _, 1, ?_, ?_, rfl⟩
  · rw [op_req δ l _ _ rfl]
    exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inr ⟨PUnit.unit, rfl, rfl⟩)⟩
  · rw [op_req δ l _ _ rfl]
    exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- **Requests are not merged**: `once l` makes two requests where `use l x`
makes one. -/
theorem once_not_use_proof (l : Lv) : ¬ Ref (once l) (use l ix) Ty.unit := by
  intro hr
  let δ : Code Sig → Bool := fun _ => true
  have hm := PreTest.trun_le_of_refinement δ (dOnce l) (dUse l ix) hr (codeEnv Δ₂_atomic)
    (once_run_mem δ l _ rfl)
  rw [trun_use] at hm
  have := (oeval_error hm).1
  simp at this

/-- Equal runs at every test model give refinement both ways. -/
theorem ref_of_runs {t u : Tm Empty Sig 2} (d : Derivation Sig Γ₀ Δ₂ t Ty.unit)
    (e : Derivation Sig Γ₀ Δ₂ u Ty.unit) (ht : TArgs S₂ t) (hu : TArgs S₂ u)
    (h : ∀ δ, trun δ d (codeEnv Δ₂_atomic) = trun δ e (codeEnv Δ₂_atomic)) :
    Ref t u Ty.unit ∧ Ref u t Ty.unit :=
  ⟨(PreTest.refinement_iff_trun_atomic Δ₂_atomic S₂ nodup_S₂ S₂_slots ht hu d e).2
      (fun δ => by rw [h δ]),
    (PreTest.refinement_iff_trun_atomic Δ₂_atomic S₂ nodup_S₂ S₂_slots hu ht e d).2
      (fun δ => by rw [h δ])⟩

theorem rep_proof (l : Lv) : Ref (rep l) (once l) Ty.unit ∧ Ref (once l) (rep l) Ty.unit :=
  ref_of_runs (dRep l) (dOnce l) (args_rep l) (args_once l) (fun δ => trun_rep δ l _)

theorem after_proof (l : Lv) :
    Ref (after l) (before l) Ty.unit ∧ Ref (before l) (after l) Ty.unit :=
  ref_of_runs (dAfter l) (dBefore l) (args_after l) (args_before l) (fun δ => trun_after δ l _)

/-- `use lo z ⊑ use hi z`, read back from the test models. -/
theorem use_mono_proof (z : Fin 2) : Ref (use .lo z) (use .hi z) Ty.unit := by
  apply (PreTest.refinement_iff_trun_atomic Δ₂_atomic S₂ nodup_S₂ S₂_slots (args_use _ z)
    (args_use _ z) (dUse .lo z) (dUse .hi z)).2
  intro δ
  rw [trun_use, trun_use]
  split
  · exact PreProdProofs.oeval_mono (k := Sum.inl ()) (show Lv.leb .lo .hi = true from rfl) _
  · exact subset_rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestExample

module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand

/-! # Proofs: one state escapes, the other spins -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitD)
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Unit))

/-- **Step 1: expand the silent row's state.** -/
theorem esc_expand : Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm escG escR) (graphTm escExp expR) PE :=
  expand_equiv' (j := 1) (τ := ![0, 0]) (jL := 1) (jR := 2)
    (fun k hk => by fin_cases k <;> simp_all) rfl escW expW
    (fun k hk => by
      fin_cases k
      · rfl
      · exact absurd rfl hk) rfl rfl rfl

theorem exp1_norm : Equiv (false : Bool) Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (flatTm exp1)
    (flatTm (.br 4 .unit : Flat QOp (3 + 2) 1)) (flatTy expR exitD) := by
  have hL : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.br 4 .unit : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.br 4 ⟨.unit, castLD (rfl : append expR exitD 4 = Un).symm .unit⟩)
  have hR : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.let₁ (.inr .unit) disp12 : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.let₁ (A := UU) ⟨.inr .unit, .inr .unit⟩ dispW)
  have e₁ := Equiv.caseBetaL (pureEff := (false : Bool)) (B := Un)
    (.bv : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (.bv 0) Un) hL hR
  have e₂ := Equiv.letBeta (pureEff := (false : Bool)) .bv
    (.bv : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (.bv 0) Un) hL
  exact e₁.trans e₂

theorem exp2_norm : Equiv (false : Bool) Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (flatTm exp2)
    (flatTm (.br 2 .unit : Flat QOp (3 + 2) 1)) (flatTy expR exitD) := by
  have hL : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.br 4 .unit : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.br 4 ⟨.unit, castLD (rfl : append expR exitD 4 = Un).symm .unit⟩)
  have hR : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.let₁ (.inr .unit) disp12 : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.let₁ (A := UU) ⟨.inr .unit, .inr .unit⟩ dispW)
  have hR₁ : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (flatTm (.let₁ (.inr .unit) disp12 : Flat QOp (3 + 2) 1)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.let₁ (A := UU) ⟨.inr .unit, .inr .unit⟩ dispW)
  have hD : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc UU)
      (flatTm (disp12 : Flat QOp (3 + 2) 2)) (flatTy expR exitD) := flatTm_hasType' dispW
  have hr₂ : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.br 2 (.bv 0) : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.br 2 ⟨.bv 0, castLD (rfl : append expR exitD 2 = Un).symm .bv⟩)
  have hl₂ : HasType QOp Γ₀ (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc Un)
      (flatTm (.br 1 (.bv 0) : Flat QOp (3 + 2) 2)) (flatTy expR exitD) :=
    flatTm_hasType' (Body.br 1 ⟨.bv 0, castLD (rfl : append expR exitD 1 = Un).symm .bv⟩)
  have e₁ := Equiv.caseBetaR (pureEff := (false : Bool)) (A := Un)
    (.bv : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (.bv 0) Un) hL hR
  have e₂ := Equiv.letBeta (pureEff := (false : Bool)) .bv
    (.bv : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) (.bv 0) Un) hR
  have e₃ : Equiv (false : Bool) Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (flatTm (.let₁ (.inr .unit) disp12 : Flat QOp (3 + 2) 1))
      (.case (.inr .unit) (flatTm (.br 1 (.bv 0) : Flat QOp (3 + 2) 2)) (flatTm (.br 2 (.bv 0) : Flat QOp (3 + 2) 2)))
      (flatTy expR exitD) :=
    Equiv.letBeta (pureEff := (false : Bool)) (.inr .unit) (.inr .unit) hD
  have e₄ := Equiv.caseBetaR (pureEff := (false : Bool)) (A := Un)
    (.unit : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) .unit Un) hl₂ hr₂
  have e₅ : Equiv (false : Bool) Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (.let₁ .unit (flatTm (.br 2 (.bv 0) : Flat QOp (3 + 2) 2))) (flatTm (.br 2 .unit : Flat QOp (3 + 2) 1))
      (flatTy expR exitD) :=
    Equiv.letBeta (pureEff := (false : Bool)) .unit .unit hr₂
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

/-- **Step 2: normalize the specialized blocks to their destinations.** -/
theorem esc_norm : Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm escExp expR) (graphTm escNorm expR) PE :=
  graphTm_block_congr' expW rfl (fun k => by
    fin_cases k
    · exact .refl (flatTm_hasType' exp0W)
    · exact exp1_norm
    · exact exp2_norm)

theorem escNorm_noSelf : (1 : Fin 3) ∉ targets (escNorm.block 1) := by decide

/-- **Step 3: eliminate the escaping state (#8140).** -/
theorem esc_final : Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm escNorm expR) (graphTm escFinal finR) PE :=
  (inlineRowAll_equiv' normW 1 escNorm_noSelf).trans
    (embed_equiv' ![0, 2] (fun _ => rfl) finW (normW.inlineRowAll 1) (fun k => by fin_cases k <;> rfl) rfl).symm

/-- **The classified program.** -/
theorem esc_classified : Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm escG escR) (graphTm escFinal finR) PE :=
  esc_expand.trans (esc_norm.trans esc_final)

/-- The remaining silent row is the canonical spin: a closed silent component. -/
theorem escFinal_spin : ClosedSilent escFinal ![false, true] := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · fin_cases c <;> simp_all
    rfl
  · fin_cases c <;> simp_all
    rfl

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample

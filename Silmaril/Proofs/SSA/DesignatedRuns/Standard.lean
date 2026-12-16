module

public import Silmaril.SSA.DesignatedRuns.Transfer.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqSound.Thms

/-!
# Direct typing on runs with the standard segment effects

Neel Krishnaswami's equality at a type validates inner equations and
preserves the standard effects. See the [guide](../../../../docs/ssa/ssa-v2/designated-runs.md).
-/

public section

namespace SSA.DesignatedRuns.Proofs

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- An inner equality semantics suffices if it preserves effects and
validates the derivable equations at flag `false`. -/
theorem transfer_of_eqSem (hW : NomSepAlg.W1 𝔸 W) {E : EqSem T} (hk : E.KeepsEff Es)
    (he : ∀ j : CEqJ T, CDerOn Sg 𝓔 Ax R (j.judg false) → j.Holds E) :
    Transfer Sg 𝓔 Ax R Es := by
  constructor
  · intro _ _ _ L r r' P _ _ _ _ _ eq _ eff
    exact CEffReg.of_eq hW hk (he (.reg L r r' P) eq) eff
  · intro _ _ _ _ L t t' _ M _ _ _ _ eq _ eff
    exact CEffLab.of_eq hW hk (he (.lab L t t' M) eq) eff

/-- For the standard effects, typed input axioms suffice. No rule is excluded. -/
theorem transfer_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
    (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P) :
    Transfer Sg 𝓔 Ax R (EffSem.std hE hI hW hL) := by
  exact transfer_of_eqSem hW (keepsEff_ofTEq hE hI hW hL)
    fun j hj => CDerOn.eq_sound_teq hE hI hW hL hS ha hx (j := j) hj

/-- Direct soundness of arbitrary region and label typings, including both
effect-equality rules. At the partial mode this gives validity on runs
and at the total mode it retains the SC total guarantee. -/
theorem typing_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
    (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : CDerOn Sg 𝓔 Ax R j) :
    j.SafeIn (scRunsSafety hE hI hW hL hS) ∧ j.Eff (EffSem.std hE hI hW hL) := by
  exact (runs_iff hE hI hW hL hS (EffGens.std hE hI hW hL hS 𝓔 ha)).2
    (transfer_std hE hI hW hL hS ha hx) j hj h

end SSA.DesignatedRuns.Proofs

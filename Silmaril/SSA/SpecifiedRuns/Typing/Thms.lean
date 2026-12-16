module

public import Silmaril.SSA.SpecifiedRuns.Typing.Defs
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqTEqSound.Thms
import Silmaril.Proofs.SSA.SpecifiedRuns.Typing

/-!
# Direct typing on SC runs for lifted specifications

New Silmaril results for Neel Krishnaswami's `ssa-v2` at `db2bf41d`.
Use his inner equality theorem and transport the designated segment proof.
-/

public section

namespace SSA.SpecifiedRuns

open Nom SepAlg Designated.Ref Designated.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- A step under lifted specifications preserves the meaning of a typing.
Only effect equality needs the derivability witnesses from `D`. -/
theorem typing_step (𝒮 : Safety.Moded T Sg) {D : CJudg T 𝓔 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hk : Transfer D R Es)
    {c : Ref.CRuleD16} {j : CJudg T 𝓔} (hc : R j.flag c)
    (hRo : c = .roInv → ∀ μ, (𝒮.rel μ).RoInv Es)
    (h : Specified.Ref.CStep Sg.lift 𝓔 Ax (fun k => D k ∧ DesignatedRuns.TyMeaning 𝒮 Es k) c j) :
    DesignatedRuns.TyMeaning 𝒮 Es j :=
  Proofs.typing_step 𝒮 hE hI hW hL hS hG hk hc hRo h

/-- Safety and segment effects for all lifted typings are equivalent to
inner effect transfer on derivable premises. -/
theorem typing_iff (𝒮 : Specified.Ref.Safety.Moded T Sg.lift)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hRo : R false .roInv → ∀ μ, (𝒮.rel μ).RoInv Es) :
    (∀ j : CJudg T 𝓔, j.IsTy → Specified.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn 𝒮 j ∧ j.Eff Es) ↔
      Transfer (Specified.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es :=
  Proofs.typing_iff 𝒮 hE hI hW hL hS hG hRo

/-- Direct typing on partial runs and SC total safety. The read-only
premise for runs is discharged using the designated segment theorem. -/
theorem runs_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) :
    (∀ j : CJudg T 𝓔, j.IsTy → Specified.Ref.CDerOn Sg.lift 𝓔 Ax R j →
      Specified.Ref.CJudg.SafeIn (Specified.Ref.scRunsSafety hE hI hW hL hS) j ∧ j.Eff Es) ↔
      Transfer (Specified.Ref.CDerOn Sg.lift 𝓔 Ax R) R Es :=
  Proofs.runs_iff hE hI hW hL hS hG

/-- It suffices to validate the inner equations in a semantics that preserves effects. -/
theorem transfer_of_eqSem (hW : NomSepAlg.W1 𝔸 W) {D : CJudg T 𝓔 → Prop}
    {E : EqSem T} (hk : E.KeepsEff Es) (he : ∀ j : CEqJ T, D (j.judg false) → j.Holds E) :
    Transfer D R Es :=
  Proofs.transfer_of_eqSem hW hk he

/-- All lifted rules are allowed with the standard segment effects,
valid action effects and input axioms sound for equality at a type. -/
theorem typing_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (ha : 𝓔.ActValid)
    (hx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L r r' P → CValidReg L r P → CValidReg L r' P → TEqAt L r r' P)
    {j : CJudg T 𝓔} (hj : j.IsTy) (h : Specified.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    Specified.Ref.CJudg.SafeIn (Specified.Ref.scRunsSafety hE hI hW hL hS) j ∧
      j.Eff (EffSem.std hE hI hW hL) :=
  Proofs.typing_std hE hI hW hL hS ha hx hj h

end SSA.SpecifiedRuns

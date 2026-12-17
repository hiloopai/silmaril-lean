module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseEq.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EraseEq.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

namespace Ref

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRuleD16 → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ∀ b, ¬ R b .eqEffectReg)
  (hE' : ∀ b, ¬ R b .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm.ObsDiscard.proof_follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j
  | .reg μ L r P ε, h => fun hν r' hr => by
    have hp := h.toMode_reg (hS _ rfl) (μ' := .part) fun e => nomatch e
    have hn := h.toMode_reg (hS _ rfl) hν
    cases hr with
    | mk A Q r₀ =>
      exact ⟨.law (Or.inr rfl) (Ty := fun _ => False) (.observeDiscard Q r') (fun _ h => h.elim)
        hp.withEq (hp.observe_discard hS hI hE hE').withEq, ε, hn.observe_discard hS hI hE hE',
        Fx.le_refl _⟩
  | .lab μ L t M, _ => fun _ t' hr => nomatch hr
  | .eqReg _ _ _ _ _, _ => trivial
  | .eqLab _ _ _ _ _, _ => trivial

end Follows

variable (hP : CRuleD16.HasPart R) {μ : Mode} {L : LTyR T.parts Γ l}

include hS hI hE hE' hP

theorem CDerOn.proof_erase_reg {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    CDerOn Sg.lift 𝓔 Ax (CRule.WithEq R) (.eqReg b L r (Designated.LTm.embAt T ξ u) P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn Sg.lift 𝓔 Ax R (.reg ν L (Designated.LTm.embAt T ξ u) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.proof_follows hS hI hE hE') hν (CTm.erase_steps hu)

theorem CDerOn.proof_erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    SSA.Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill (Designated.LTm.embAt T ξ u)) :=
  CDerOn.ctxEq_inner hEq hNI hW1 hLoc hSg hAx h𝓔 (fun _ _ => hA1)
    (CRule.WithEq.noEqEffect hE hE' true)
    (h.proof_erase_reg hS hI hE hE' hP (b := false) (Mode.Below.refl μ) hu).1

end Ref

end SSA.Va743ddf4

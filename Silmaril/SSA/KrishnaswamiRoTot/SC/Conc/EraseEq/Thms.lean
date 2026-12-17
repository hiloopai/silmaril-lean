module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaStoup.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesT3.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Conc.EraseEq

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/EraseEq.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {𝓔 : CEffAlg T} {Sg : Specs I.toInterpretation} {Ax : CAx T} {R : Bool → CRule → Prop}
    {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : CRule.NoRo R) (hE : ∀ b, ¬ R b .eqEffectReg)
  (hE' : ∀ b, ¬ R b .eqEffectLab) {ν : Mode}

section Follows

include hS hI hE hE'

theorem CTm.ObsDiscard.follows :
    ∀ j : CJudg T 𝓔, CDerOn Sg.lift 𝓔 Ax R j → CJudg.Follows Sg.lift Ax R b ν CTm.ObsDiscard j :=
  CTm.ObsDiscard.proof_follows hS hI hE hE'

end Follows

variable (hP : CRule.HasPart R) {μ : Mode} {L : LTyR T.parts Γ l}

include hS hI hE hE' hP

theorem CDerOn.erase_reg {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hu : r.erase = some u) :
    CDerOn Sg.lift 𝓔 Ax (CRule.WithEq R) (.eqReg b L r (Designated.LTm.embAt T ξ u) P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn Sg.lift 𝓔 Ax R (.reg ν L (Designated.LTm.embAt T ξ u) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') hν (CTm.erase_steps hu)

theorem CDerOn.erase_lab {k : S.LTy} {t : CTm T Γ ξ l (.lab k)} {u : LTm S ξ.ctx l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hu : t.erase = some u) :
    CDerOn Sg.lift 𝓔 Ax (CRule.WithEq R) (.eqLab b L t (Designated.LTm.embAt T ξ u) M) ∧ CDerOn Sg.lift 𝓔 Ax R (.lab ν L (Designated.LTm.embAt T ξ u) M) :=
  h.follows_steps_lab hS hI hE hE' hP CTm.ObsDiscard.substClosed
    (CTm.ObsDiscard.follows hS hI hE hE') hν (CTm.erase_steps hu)

theorem CDerOn.erase_ctxEq [Nonempty T.Fml] (hEq : I.mach.Equivariant) (hNI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid) (hA1 : 𝓔.NoAcquire1)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {r : CTm T Γ ξ l .reg} {u : LTm S ξ.ctx l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (hu : r.erase = some u) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill (Designated.LTm.embAt T ξ u)) :=
  CDerOn.ctxEq_inner hEq hNI hW1 hLoc hSg hAx h𝓔 (fun _ _ => hA1)
    (CRule.WithEq.noEqEffect hE hE' true)
    (h.erase_reg hS hI hE hE' hP (b := false) (Mode.Below.refl μ) hu).1

end SSA.V029ee33c.Ref

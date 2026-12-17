module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrder.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Conc.SoundOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- Typing safety and run effects when enabled inner equation rules supply directional refinement. -/
theorem CDerOn.effR {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hRo : ∀ b, ¬ R b .roInv)
    (hEqR : R false .eqEffectReg → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
      {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ},
      RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg false L r r' P) →
      ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
        _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1)
    (hEqL : R false .eqEffectLab → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
      {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k},
      RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqLab false L t t' M) →
      ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
        supp q.1 ⊆ D → _root_.SSA.Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1)
    {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ∧ CJudg.EffR j :=
  CDerOn.proof_effR hE hI hW1 hL hSg h𝓔 hnb hRo hEqR hEqL h

section Corollaries

variable {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)

include hE hI hW1 hL hSg h𝓔 hnb hRo hR hR'

theorem CDerOn.reg_effR {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) : SC.CEffRegR L r P (𝓔.fx ε) :=
  CDerOn.proof_reg_effR hE hI hW1 hL hSg h𝓔 hnb hRo hR hR' h

theorem CDerOn.lab_effR {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.lab μ L t M)) : SC.CEffLabR L t M :=
  CDerOn.proof_lab_effR hE hI hW1 hL hSg h𝓔 hnb hRo hR hR' h

end Corollaries

end SSA.V4b3f8f5b.Ref

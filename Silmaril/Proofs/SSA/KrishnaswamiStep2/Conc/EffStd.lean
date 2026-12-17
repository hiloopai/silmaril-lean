module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStd.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.Vff77e904.SC.EffGens.proof_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlg T) (h𝓔 : 𝓔.ActValid) : SC.EffGens (EffSem.std hE hI hW1 hL) Sg 𝓔 where
  act f v π hπ a b h hh D _ _ := by
    cases π with
    | ro =>
      obtain ⟨x, hx⟩ := act_step_ro (Sg.sp f) (hSg f) hh hL (h𝓔.ro_act f v hπ)
      exact Machine.psiRo_op (M := I.Mt) (a := ⟨.inl f, a⟩) D hx
    | det =>
      exact Machine.psiDet_op (M := I.Mt) (a := ⟨.inl f, a⟩) D fun g w hj =>
        act_step_det (Sg.sp f) (hSg f) hh (h𝓔.det_act f v hπ) hj
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (a := ⟨.inl f, a⟩) (Model.mt_persAct hL hW1 _) D
        fun g w hj => act_step (Sg.sp f) (hSg f) hh hj
  observe π hπ A 𝓟 hd e h hh D _ _ := by
    have hs : ∀ g w, Join h g w → I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
      fun g w hj => observe_step hW1 hd hh hj
    cases π with
    | ro => exact Machine.psiRo_op (M := I.Mt) D hs
    | det => exact Machine.psiDet_op (M := I.Mt) D fun g w hj => ⟨_, hs g w hj⟩
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (Model.mt_persAct hL hW1 _) D
        fun g w hj => ⟨_, hs g w hj, Set.singleton_ne_empty _⟩

end Ref

end SSA.Vff77e904

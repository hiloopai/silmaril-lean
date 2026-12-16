module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffStd.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem Graded.EffGens.proof_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : SpecsD16 I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : Graded.CEffAlg T) (h𝓔 : 𝓔.ActValid) : Graded.EffGens (EffSemD16.std hE hI hW1 hL) Sg 𝓔 where
  act f v π hπ a b h hh D _ _ := by
    cases π with
    | ro =>
      obtain ⟨x, hx⟩ := act_step_roD16 (Sg.sp f) (hSg f) hh hL (h𝓔.ro_act f v hπ)
      exact Machine.psiRo_op (M := I.Mt) (a := ⟨.inl f, a⟩) D hx
    | det =>
      exact Machine.psiDet_op (M := I.Mt) (a := ⟨.inl f, a⟩) D fun g w hj =>
        act_step_detD16 (Sg.sp f) (hSg f) hh (h𝓔.det_act f v hπ) hj
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (a := ⟨.inl f, a⟩) (ModelD16.mt_persAct hL hW1 _) D
        fun g w hj => act_stepD16 (Sg.sp f) (hSg f) hh hj
  observe π hπ A 𝓟 hd e h hh D _ _ := by
    have hs : ∀ g w, Join h g w → I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
      fun g w hj => observe_stepD16 hW1 hd hh hj
    cases π with
    | ro => exact Machine.psiRo_op (M := I.Mt) D hs
    | det => exact Machine.psiDet_op (M := I.Mt) D fun g w hj => ⟨_, hs g w hj⟩
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (ModelD16.mt_persAct hL hW1 _) D
        fun g w hj => ⟨_, hs g w hj, Set.singleton_ne_empty _⟩

end Ref

end SSA

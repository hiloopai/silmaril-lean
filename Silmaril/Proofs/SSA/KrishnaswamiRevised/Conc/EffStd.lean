module

public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffStd.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem EffGensRev.proof_std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Sg : Specs I} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (𝓔 : CEffAlgRev T) : EffGensRev (EffSem.std hE hI hW1 hL) Sg 𝓔 where
  act f v π hπ a b h hh D _ _ := by
    cases π with
    | ro =>
      obtain ⟨x, hx⟩ := act_step_ro (Sg.sp f) (hSg f) hh hL (𝓔.ro_act f v hπ)
      exact Machine.psiRo_op (M := I.Mt) (a := ⟨.inl f, a⟩) D hx
    | det =>
      exact Machine.psiDet_op (M := I.Mt) (a := ⟨.inl f, a⟩) D fun g w hj =>
        act_step_det (Sg.sp f) (hSg f) hh (𝓔.det_act f v hπ) hj
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (a := ⟨.inl f, a⟩) (Model.mt_persAct hL hW1 _) D
        fun g w hj => act_step (Sg.sp f) (hSg f) hh hj
  exhale π hπ A 𝓟 hd e h hh D _ _ := by
    have hs : ∀ g w, Join h g w → I.Mt.step ⟨.inr (.exhale A), 𝓟⟩ w = some {Res.mk ∅ (e, g)} :=
      fun g w hj => exhale_step hW1 hd hh hj
    cases π with
    | ro => exact absurd hπ 𝓔.not_ro_exhale
    | det => exact Machine.psiDet_op (M := I.Mt) D fun g w hj => ⟨_, hs g w hj⟩
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (Model.mt_persAct hL hW1 _) D
        fun g w hj => ⟨_, hs g w hj, Set.singleton_ne_empty _⟩
  observe π hπ A 𝓟 hd e h hh D _ _ := by
    have hs : ∀ g w, Join h g w → I.Mt.step ⟨.inr (.observe A), 𝓟⟩ w = some {Res.mk ∅ (e, w)} :=
      fun g w hj => observe_step hW1 hd hh hj
    cases π with
    | ro => exact Machine.psiRo_op (M := I.Mt) D hs
    | det => exact Machine.psiDet_op (M := I.Mt) D fun g w hj => ⟨_, hs g w hj⟩
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (Model.mt_persAct hL hW1 _) D
        fun g w hj => ⟨_, hs g w hj, Set.singleton_ne_empty _⟩
  new π hπ D := by
    have hs : ∀ w : W, ∃ l : 𝔸, I.Mt.step ⟨.inr .new, PUnit.unit⟩ w = some {Res.mk {l} (l, w)} :=
      fun w => by
        obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
        exact ⟨l, new_step hl⟩
    cases π with
    | ro => exact absurd hπ 𝓔.not_ro_new
    | det =>
      exact Machine.psiDet_op (M := I.Mt) D fun g w _ => by
        obtain ⟨l, hl⟩ := hs w
        exact ⟨_, hl⟩
    | nb =>
      exact Machine.psiNb_op (M := I.Mt) (Model.mt_persAct hL hW1 _) D fun g w _ => by
        obtain ⟨l, hl⟩ := hs w
        exact ⟨_, hl, Set.singleton_ne_empty _⟩

end Ref

end SSA

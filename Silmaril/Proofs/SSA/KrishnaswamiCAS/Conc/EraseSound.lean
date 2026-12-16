module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseSound.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseSound.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg →
    ETm S T.tid T.lck Γ L .reg → Prop}

theorem CCtx9BA.proof_er_plug_eeqv {K : S.CTy} (C : CCtx9BA T Γ' ξ' l' Γ ξ l K) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (h : EEqv AxE r.er r'.er) : EEqv AxE (C.plug r).er (C.plug r').er := by
  induction C with
  | hole => exact h
  | fst C ih => exact .fst_congr ih
  | snd C ih => exact .snd_congr ih
  | pairL C s ih => exact .pair_congr ih (.refl _)
  | pairR t C ih => exact .pair_congr (.refl _) ih
  | lam C ih => exact .lam_congr ih
  | fixL C t ih => exact .fix_congr ih (.refl _)
  | fixR s C ih => exact .fix_congr (.refl _) ih
  | app C v ih => exact .app_congr ih (.refl _)
  | let_ v C ih => exact .let_congr (.refl _) ih
  | op f v C ih => exact .op_congr f (.refl _) ih
  | letpair v C ih => exact .letpair_congr (.refl _) ih
  | caseL v C r₂ ih => exact .case_congr (.refl _) ih (.refl _)
  | caseR v r₁ C ih => exact .case_congr (.refl _) (.refl _) ih
  | sletL C u ih => exact .slet_congr ih (.refl _)
  | sletR t C ih => exact .slet_congr (.refl _) ih
  | observe A P C ih => exact ih
  | forkL P Q C r₂ ih => exact .fork_congr ih (.refl _)
  | forkR P Q c C ih => exact .fork_congr (.refl _) ih
  | join v C ih => exact .join_congr (.refl _) ih
  | detach v C ih => exact .detach_congr (.refl _) ih
  | newlock R C ih => exact .newlock_congr ih
  | acquire v C ih => exact .acquire_congr (.refl _) ih
  | release v C ih => exact .release_congr (.refl _) ih
  | destroy v C ih => exact .destroy_congr (.refl _) ih

theorem CCtx9BA.proof_er_plug_den_eq (hAxE : AxLab T AxE) (C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg)
    {r r' : CTm9BA T Γ' ξ' l' .reg} (h : EEqv AxE r.er r'.er) :
    (C.plug r).er.den T = (C.plug r').er.den T :=
  EEqv.den_eq hAxE (C.proof_er_plug_eeqv h)

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer9BA.proof_out_eq_of_er_eeqv (hAxE : AxLab T AxE) {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : EEqv AxE r.er r'.er)
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨h1, h2, -⟩ := CCtxDer9BA.out_er_plug hE hI hW1 hL hSg hR hR' hv hC γ hp hj
  obtain ⟨h1', h2', -⟩ := CCtxDer9BA.out_er_plug hE hI hW1 hL hSg hR hR' hv' hC γ hp hj
  rw [CCtx9BA.proof_er_plug_den_eq hAxE C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

theorem CCtxDer9BA.proof_out_eq_of_er_eeqv_any (hAxE : AxLab T AxE) {R : Bool → CRuleD16 → Prop}
    {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P')
    (he : EEqv AxE r.er r'.er) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  have hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe := fun _ hj =>
    CDerOn9BA.safe_any hE hI hW1 hL hSg hAx hj
  have v : CValidReg9BA L (C.plug r) P := CEqReg9BA.left (E := EqSemD16.ofSafe T hE hW1)
    (CCtxDer9BA.sound_of hE hI hW1 hL hSg hV _ (CEqReg9BA.refl hE hW1 hv) hC)
  have v' : CValidReg9BA L (C.plug r') P := CEqReg9BA.left (E := EqSemD16.ofSafe T hE hW1)
    (CCtxDer9BA.sound_of hE hI hW1 hL hSg hV _ (CEqReg9BA.refl hE hW1 hv') hC)
  obtain ⟨h1, h2, -⟩ := CValidReg9BA.out_er hE hW1 v γ hp hj
  obtain ⟨h1', h2', -⟩ := CValidReg9BA.out_er hE hW1 v' γ hp hj
  rw [CCtx9BA.proof_er_plug_den_eq hAxE C he] at h1
  exact ⟨h1.trans h1'.symm, h2, h2'⟩

end Layers

end Ref

end SSA

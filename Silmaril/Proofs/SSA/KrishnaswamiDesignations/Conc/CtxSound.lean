module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/CtxSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDer.proof_sound_aux {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CEqReg E L' r r' P' → (J.eq r r').Holds E := by
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | hole =>
    intro r r' he
    exact he
  | conseq _ hP ih =>
    intro r r' he
    exact CEqReg.conseq (ih he) hP
  | narrowReg _ hs ih =>
    intro r r' he
    exact CEqReg.narrow (ih he) hs.sound.1
  | or _ _ ih ih2 =>
    intro r r' he
    exact CEqReg.or (ih he) (ih2 he)
  | bot =>
    intro r r' he
    exact CEqReg.bot
  | @ex Γ' ξ' l' L' P' Γ ξ l L A C P _ ih =>
    intro r r' he
    have h₁ : CEqReg E L.wk ((C.ren MRen.wkG).plug (r.ren (C.renHole (MRen.wkG (A := A)))))
        ((C.ren MRen.wkG).plug (r'.ren (C.renHole MRen.wkG))) P := ih (he.ren _)
    rw [← CCtx.plug_ren, ← CCtx.plug_ren] at h₁
    exact CEqReg.ex h₁
  | meet _ _ ih ih2 =>
    intro r r' he
    exact CEqLab.meet (ih he) (ih2 he)
  | @exLab Γ' ξ' l' L' P' Γ ξ l k L A C M _ ih =>
    intro r r' he
    have h₁ : CEqLab E L.wk ((C.ren MRen.wkG).plug (r.ren (C.renHole (MRen.wkG (A := A)))))
        ((C.ren MRen.wkG).plug (r'.ren (C.renHole MRen.wkG))) M := ih (he.ren _)
    rw [← CCtx.plug_ren, ← CCtx.plug_ren] at h₁
    exact CEqLab.exLab h₁
  | frameReg _ F ih =>
    intro r r' he
    exact CEqReg.frame hW1 (ih he) F
  | effReg _ hs ih =>
    intro r r' he
    exact CEqReg.narrow (ih he) fun γ e => (LTyR.at_eq_of_set_eq hs γ e).subset
  | subLab _ hs ih =>
    intro r r' he
    exact CEqLab.sub (ih he) hs.sound.1
  | narrowLab _ hs ih =>
    intro r r' he
    exact CEqLab.narrow (ih he) hs.sound.1
  | frameLab _ F ih =>
    intro r r' he
    exact CEqLab.frame hW1 (ih he) F
  | effLab _ hs hs' ih =>
    intro r r' he
    exact CEqLab.sub (CEqLab.narrow (ih he) fun γ e => (LTyR.at_eq_of_set_eq hs γ e).subset)
      fun γ e => (LTyR.at_eq_of_set_eq hs' γ e).superset
  | fst _ ih =>
    intro r r' he
    exact CEqLab.fst (ih he)
  | snd _ ih =>
    intro r r' he
    exact CEqLab.snd (ih he)
  | pairL _ hs ih =>
    intro r r' he
    exact CEqLab.pair (ih he) (CEqLab.refl hE hW1 (hV _ hs))
  | pairR hs _ ih =>
    intro r r' he
    exact CEqLab.pair (CEqLab.refl hE hW1 (hV _ hs)) (ih he)
  | lam φ _ ih =>
    intro r r' he
    exact CEqLab.lam φ (ih he)
  | fixL _ hs ih =>
    intro r r' he
    exact CEqLab.fix (ih he) (CEqLab.refl hE hW1 (hV _ hs))
  | fixR hs _ ih =>
    intro r r' he
    exact CEqLab.fix (CEqLab.refl hE hW1 (hV _ hs)) (ih he)
  | sletLabL _ hs ih =>
    intro r r' he
    exact CEqLab.slet (ih he) (CEqLab.refl hE hW1 (hV _ hs))
  | sletLabR hs _ ih =>
    intro r r' he
    exact CEqLab.slet (CEqLab.refl hE hW1 (hV _ hs)) (ih he)
  | app _ v ih =>
    intro r r' he
    exact CEqReg.app (ih he) v
  | let_ _ ih =>
    intro r r' he
    exact CEqReg.let_ (ih he)
  | letpair _ ih =>
    intro r r' he
    exact CEqReg.letpair (ih he)
  | op v e _ ih =>
    intro r r' he
    exact CEqReg.op hE hW1 hI hL _ (hSg _) v e (ih he)
  | opFresh v e hf _ ih =>
    intro r r' he
    exact CEqReg.opFresh hE hW1 hI hL _ (hfr _ hf) v e (ih he)
  | caseL _ hs ih =>
    intro r r' he
    exact CEqReg.case (ih he) (CEqReg.refl hE hW1 (hV _ hs))
  | caseR hs _ ih =>
    intro r r' he
    exact CEqReg.case (CEqReg.refl hE hW1 (hV _ hs)) (ih he)
  | sletRegL _ hs ih =>
    intro r r' he
    exact CEqReg.slet (ih he) (CEqReg.refl hE hW1 (hV _ hs))
  | sletRegR hs _ ih =>
    intro r r' he
    exact CEqReg.slet (CEqLab.refl hE hW1 (hV _ hs)) (ih he)
  | observe e hf ho _ ih =>
    intro r r' he
    exact CEqReg.observe hE hW1 e hf ho (ih he)
  | forkL hΦ hent hP _ hs ih =>
    intro r r' he
    exact CEqReg.fork hE hW1 hP ((ih he).conseq (hΦ.and_ceil_entails hent))
      (CEqReg.refl hE hW1 (hV _ hs))
  | forkR hΦ hent hP hs _ ih =>
    intro r r' he
    exact CEqReg.fork hE hW1 hP
      ((CEqReg.refl hE hW1 (hV _ hs)).conseq (hΦ.and_ceil_entails hent)) (ih he)
  | join _ ih =>
    intro r r' he
    exact CEqReg.join hE hW1 (ih he)
  | detach hQ _ ih =>
    intro r r' he
    exact CEqReg.detach hE hW1 hQ (ih he)
  | newlock hP _ ih =>
    intro r r' he
    exact CEqReg.newlock hE hW1 hP (ih he)
  | acquire _ ih =>
    intro r r' he
    exact CEqReg.acquire hE hW1 (ih he)
  | release _ ih =>
    intro r r' he
    exact CEqReg.release hE hW1 (ih he)
  | destroy _ ih =>
    intro r r' he
    exact CEqReg.destroy hE hW1 (ih he)

theorem CCtxDer.proof_sound_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound_aux hE hI hW1 hL hSg hV E h he

theorem CCtxDer.proof_sound (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' hj).1) E he h

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem _root_.SSA.Designated.SC.PoolEqAt.proof_out_eq {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (hv : CValidReg L r P) (hv' : CValidReg L r' P) (h : PoolEqAt r r' P)
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w := by
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸, D = supp γ ∪ supp h₀ ∪ supp g := ⟨_, rfl⟩
  have hγ : supp γ ⊆ D := hD ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hh : supp h₀ ⊆ D := hD ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hg : supp g ⊆ D := hD ▸ Finset.subset_union_right
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ D := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact hh
  have s := safeD_univ (hv γ _ hp _ hγ hq)
  have s' := safeD_univ (hv' γ _ hp _ hγ hq)
  obtain ⟨h1, h2⟩ := h γ _ hp _ hγ hq
  exact Pool.EquivRev.out_closed (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩ hh hg hj

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

theorem CCtxDer.proof_out_eq_of_poolEqAt (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : PoolEqAt r r' P') {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  obtain ⟨h1, h2, h3⟩ := (ceqReg_pool_iff hE hI hW1 hL).1
    (CCtxDer.proof_sound hE hI hW1 hL hSg h𝓔 hR hR' _
      ((ceqReg_pool_iff hE hI hW1 hL).2 ⟨hv, hv', he⟩) hC)
  exact PoolEqAt.proof_out_eq hE hI hW1 h1 h2 h3 γ hp hj

end Out

end Ref

end SSA.Designated

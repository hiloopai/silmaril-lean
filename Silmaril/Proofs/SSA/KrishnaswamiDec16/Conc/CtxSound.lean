module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxSound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem CCtxDerD16.proof_sound_aux {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOnD16 Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemD16 T) {J : CCtxJD16 T Γ' l'} (h : CCtxDerD16 Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTmD16 T Γ' l' .reg}, CEqRegD16 E L' r r' P' → (J.eq r r').Holds E := by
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
    exact CEqRegD16.conseq (ih he) hP
  | narrowReg _ hs ih =>
    intro r r' he
    exact CEqRegD16.narrow (ih he) hs.sound.1
  | or _ _ ih ih2 =>
    intro r r' he
    exact CEqRegD16.or (ih he) (ih2 he)
  | bot =>
    intro r r' he
    exact CEqRegD16.bot
  | @ex Γ' l' L' P' Γ l L A C P _ ih =>
    intro r r' he
    have h₁ : CEqRegD16 E L.wk ((C.ren Ren.wk).plug (r.ren (C.renHole (Ren.wk (A := A)))))
        ((C.ren Ren.wk).plug (r'.ren (C.renHole Ren.wk))) P := ih (he.ren _)
    rw [← CCtxD16.plug_ren, ← CCtxD16.plug_ren] at h₁
    exact CEqRegD16.ex h₁
  | meet _ _ ih ih2 =>
    intro r r' he
    exact CEqLabD16.meet (ih he) (ih2 he)
  | @exLab Γ' l' L' P' Γ l k L A C M _ ih =>
    intro r r' he
    have h₁ : CEqLabD16 E L.wk ((C.ren Ren.wk).plug (r.ren (C.renHole (Ren.wk (A := A)))))
        ((C.ren Ren.wk).plug (r'.ren (C.renHole Ren.wk))) M := ih (he.ren _)
    rw [← CCtxD16.plug_ren, ← CCtxD16.plug_ren] at h₁
    exact CEqLabD16.exLab h₁
  | frameReg _ F ih =>
    intro r r' he
    exact CEqRegD16.frame hW1 (ih he) F
  | effReg _ hs ih =>
    intro r r' he
    exact CEqRegD16.narrow (ih he) fun γ e => (LTyRD16.at_eq_of_set_eq hs γ e).subset
  | subLab _ hs ih =>
    intro r r' he
    exact CEqLabD16.sub (ih he) hs.sound.1
  | narrowLab _ hs ih =>
    intro r r' he
    exact CEqLabD16.narrow (ih he) hs.sound.1
  | frameLab _ F ih =>
    intro r r' he
    exact CEqLabD16.frame hW1 (ih he) F
  | effLab _ hs hs' ih =>
    intro r r' he
    exact CEqLabD16.sub (CEqLabD16.narrow (ih he) fun γ e => (LTyRD16.at_eq_of_set_eq hs γ e).subset)
      fun γ e => (LTyRD16.at_eq_of_set_eq hs' γ e).superset
  | fst _ ih =>
    intro r r' he
    exact CEqLabD16.fst (ih he)
  | snd _ ih =>
    intro r r' he
    exact CEqLabD16.snd (ih he)
  | pairL _ hs ih =>
    intro r r' he
    exact CEqLabD16.pair (ih he) (CEqLabD16.refl hE hW1 (hV _ hs))
  | pairR hs _ ih =>
    intro r r' he
    exact CEqLabD16.pair (CEqLabD16.refl hE hW1 (hV _ hs)) (ih he)
  | lam φ _ ih =>
    intro r r' he
    exact CEqLabD16.lam φ (ih he)
  | fixL _ hs ih =>
    intro r r' he
    exact CEqLabD16.fix (ih he) (CEqLabD16.refl hE hW1 (hV _ hs))
  | fixR hs _ ih =>
    intro r r' he
    exact CEqLabD16.fix (CEqLabD16.refl hE hW1 (hV _ hs)) (ih he)
  | sletLabL _ hs ih =>
    intro r r' he
    exact CEqLabD16.slet (ih he) (CEqLabD16.refl hE hW1 (hV _ hs))
  | sletLabR hs _ ih =>
    intro r r' he
    exact CEqLabD16.slet (CEqLabD16.refl hE hW1 (hV _ hs)) (ih he)
  | app _ v ih =>
    intro r r' he
    exact CEqRegD16.app (ih he) v
  | let_ _ ih =>
    intro r r' he
    exact CEqRegD16.let_ (ih he)
  | letpair _ ih =>
    intro r r' he
    exact CEqRegD16.letpair (ih he)
  | op v e _ ih =>
    intro r r' he
    exact CEqRegD16.op hE hW1 hI hL _ (hSg _) v e (ih he)
  | opFresh v e hf _ ih =>
    intro r r' he
    exact CEqRegD16.opFresh hE hW1 hI hL _ (hfr _ hf) v e (ih he)
  | caseL _ hs ih =>
    intro r r' he
    exact CEqRegD16.case (ih he) (CEqRegD16.refl hE hW1 (hV _ hs))
  | caseR hs _ ih =>
    intro r r' he
    exact CEqRegD16.case (CEqRegD16.refl hE hW1 (hV _ hs)) (ih he)
  | sletRegL _ hs ih =>
    intro r r' he
    exact CEqRegD16.slet (ih he) (CEqRegD16.refl hE hW1 (hV _ hs))
  | sletRegR hs _ ih =>
    intro r r' he
    exact CEqRegD16.slet (CEqLabD16.refl hE hW1 (hV _ hs)) (ih he)
  | observe e hf _ ih =>
    intro r r' he
    exact CEqRegD16.observe hE hW1 e hf (ih he)
  | forkL hΦ hent hP _ hs ih =>
    intro r r' he
    exact CEqRegD16.fork hE hW1 hP ((ih he).conseq (hΦ.and_ceil_entails hent))
      (CEqRegD16.refl hE hW1 (hV _ hs))
  | forkR hΦ hent hP hs _ ih =>
    intro r r' he
    exact CEqRegD16.fork hE hW1 hP
      ((CEqRegD16.refl hE hW1 (hV _ hs)).conseq (hΦ.and_ceil_entails hent)) (ih he)
  | join _ ih =>
    intro r r' he
    exact CEqRegD16.join hE hW1 (ih he)
  | detach hQ _ ih =>
    intro r r' he
    exact CEqRegD16.detach hE hW1 hQ (ih he)
  | newlock hP _ ih =>
    intro r r' he
    exact CEqRegD16.newlock hE hW1 hP (ih he)
  | acquire _ ih =>
    intro r r' he
    exact CEqRegD16.acquire hE hW1 (ih he)
  | release _ ih =>
    intro r r' he
    exact CEqRegD16.release hE hW1 (ih he)
  | destroy _ ih =>
    intro r r' he
    exact CEqRegD16.destroy hE hW1 (ih he)

theorem CCtxDerD16.proof_sound_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOnD16 Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemD16 T) {r r' : CTmD16 T Γ' l' .reg} (he : CEqRegD16 E L' r r' P') {J : CCtxJD16 T Γ' l'}
    (h : CCtxDerD16 Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDerD16.proof_sound_aux hE hI hW1 hL hSg hV E h he

theorem CCtxDerD16.proof_sound {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    (E : EqSemD16 T) {r r' : CTmD16 T Γ' l' .reg} (he : CEqRegD16 E L' r r' P') {J : CCtxJD16 T Γ' l'}
    (h : CCtxDerD16 Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDerD16.proof_sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOnD16.valid_std hE hI hW1 hL hSg hR hR' hj).1) E he h

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem PoolEqAtD16.proof_out_eq {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) (h : PoolEqAtD16 r r' P)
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
  have s := safeD_univD16 (hv γ _ hp _ hγ hq)
  have s' := safeD_univD16 (hv' γ _ hp _ hγ hq)
  obtain ⟨h1, h2⟩ := h γ _ hp _ hγ hq
  exact Pool.EquivRev.out_closed (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩ hh hg hj

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

theorem CCtxDerD16.proof_out_eq_of_poolEqAt {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTmD16 T Γ' l' .reg} (hv : CValidRegD16 L' r P')
    (hv' : CValidRegD16 L' r' P') (he : PoolEqAtD16 r r' P') {Γ : Ctx S} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {C : CCtxD16 T Γ' l' Γ l .reg} {P : CAssnD16 T Γ}
    (hC : CCtxDerD16 Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  obtain ⟨h1, h2, h3⟩ := (ceqReg_pool_iffD16 hE hI hW1 hL).1
    (CCtxDerD16.proof_sound hE hI hW1 hL hSg hR hR' _
      ((ceqReg_pool_iffD16 hE hI hW1 hL).2 ⟨hv, hv', he⟩) hC)
  exact PoolEqAtD16.proof_out_eq hE hI hW1 h1 h2 h3 γ hp hj

end Out

end Ref

end SSA

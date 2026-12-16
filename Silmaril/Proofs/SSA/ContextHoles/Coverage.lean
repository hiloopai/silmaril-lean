module

public import Silmaril.SSA.ContextHoles.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
import Silmaril.Proofs.SSA.ContextHoles.Interpretation
import Silmaril.Proofs.SSA.ContextHoles.Contracts

/-!
# Coverage of typed contexts by semantic tree programs

New representation proof following Neel Krishnaswami’s *ssa-v2*,
`Conc/CtxSound.lean`, `Conc/EqSem.lean` and `Conc/EqCong.lean`.
See `docs/ssa/guides/ssa-context-holes.md` for the source pin and scope.
-/

public section

namespace SSA.Ref.ContextHoles

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ : Ctx S} {l₀ : S.LTy}

namespace Proofs

variable {Γ' Γ Δ : Ctx S} {l' l : S.LTy} {L₀ : LTyR T.parts Γ₀ l₀} {P₀ : CAssn T Γ₀}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : CRule → Prop}
  {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

private def reindex (ρ : Ren Γ' Δ) (t : Filling T Γ' l') : Filling T Δ l' where
  run δ := t.run (I.renEnv ρ δ)
  equivar π δ := by rw [I.renEnv_smul, t.equivar]

private theorem regions_ren {g : Filling T Γ₀ l₀ → Filling T Γ' l'}
    (h : Regions L₀ P₀ L' (fun r => (g r).run) P') (ρ : Ren Γ' Δ) :
    Regions L₀ P₀ (L'.ren ρ) (fun r => (reindex ρ (g r)).run) (P'.ren ρ) := by
  intro δ q hq D hD hp
  have hm : q ∈ P'.sat (I.renEnv ρ δ) := by
    rw [← T.renEnv_eq]
    exact hq
  unfold At
  rw [postD_ren]
  exact h (I.renEnv ρ δ) q hm D ((Model.supp_renEnv (I := I) ρ δ).trans hD) hp

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
include hE hI hW1 hL hSg

theorem covers_comp (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    {J : CCtxJ T Γ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ (g : Filling T Γ₀ l₀ → Filling T Γ' l'),
      Regions L₀ P₀ L' (fun r => (g r).run) P' → Covers L₀ P₀ g J := by
  have hfr : ∀ f, Sg.fresh f → (Sg.sp f).Valid True := fun f hf a b h hh g w hj => by
    obtain ⟨O, h1, h2, h3⟩ := hSg f a b h hh g w hj
    refine ⟨O, h1, h2, fun o ho => ?_⟩
    obtain ⟨B, x, h', w', e1, e2, e3, e4, e5, e6⟩ := h3 o ho
    exact ⟨B, x, h', w', e1, e2, e3, e4, e5, fun _ => e6 hf⟩
  induction h with
  | hole => exact fun _ hg => hg
  | conseq _ hP ih => exact fun g hg γ q hm => ih g hg γ q (hP γ hm)
  | narrowReg _ hL ih =>
    exact fun g hg γ q hm D hγ hp => narrow (ih g hg γ q hm D hγ hp) (hL.sound.1 γ)
  | or _ _ ih ih' =>
    exact fun g hg γ q hm => hm.elim (ih g hg γ q) (ih' g hg γ q)
  | bot => exact fun _ _ _ _ hm => hm.elim
  | frameReg _ F ih =>
    intro g hg γ q hm D hγ hp
    obtain ⟨q₁, f, hq, hf, hj⟩ := hm
    exact frameAt hW1 hp (ih g hg γ q₁ hq D hγ ((supp_left_of_join hW1 hj).trans hp)) hf hj
  | effReg _ hs ih =>
    exact fun g hg γ q hm D hγ hp => narrow (ih g hg γ q hm D hγ hp)
      fun e => (LTyR.at_eq_of_set_eq hs γ e).subset
  | subLab _ hs ih =>
    exact fun g hg γ e q hm => ih g hg γ e q (hs.sound.1 γ e hm)
  | narrowLab _ hs ih =>
    exact fun g hg γ e q hm D hγ hp => narrow (ih g hg γ e q hm D hγ hp) (hs.sound.1 γ)
  | frameLab _ F ih =>
    intro g hg γ e q hm D hγ hp
    rw [LTyR.at_star] at hm
    obtain ⟨q₁, f, hq, hf, hj⟩ := hm
    exact frameAt hW1 hp (ih g hg γ e q₁ hq D hγ ((supp_left_of_join hW1 hj).trans hp)) hf hj
  | effLab _ hs hs' ih =>
    intro g hg γ e q hm D hγ hp
    exact narrow (ih g hg γ e q ((LTyR.at_eq_of_set_eq hs' γ e).superset hm) D hγ hp)
      fun z => (LTyR.at_eq_of_set_eq hs γ z).subset
  | @ex Γ' l' L' P' Γ l L A C P _ ih =>
    intro g hg γ q hm D hγ hp
    obtain ⟨a, ha⟩ := hm
    let ρ := C.renHole (Ren.wk (A := A))
    have h₁ := ih (fun w => reindex ρ (g w)) (regions_ren hg ρ) (γ, a) q ha (D ∪ supp a)
      (by rw [supp_cons]; exact Finset.union_subset_union_left hγ)
      (hp.trans Finset.subset_union_left)
    unfold At at h₁
    simp only [ρ, reindex, eval_ren, I.renEnv_wk, postD_wk] at h₁
    exact Program.forget (supports_mono hγ (supports_postD L γ q.2))
      (fun w => supports_mono hγ (supports_eval (g w) C γ)) hp
      (h₁.conseq (fun _ _ hx => hx.1) (fun _ => subset_rfl))
  | @fst _ _ _ _ Γ l k k' L M₁ M₂ C _ ih =>
    intro g hg γ e q hq D hD hqD
    have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
    exact ih g hg γ (.inl e) q hq D (by rw [e1]; exact hD) hqD
  | @snd _ _ _ _ Γ l k k' L M₁ M₂ C _ ih =>
    intro g hg γ e q hq D hD hqD
    have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
    exact ih g hg γ (.inr e) q hq D (by rw [e1]; exact hD) hqD
  | @pairL _ _ _ _ Γ l k k' L M₁ M₂ C t _ ht ih =>
    intro g hg γ e q hq D hD hqD
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ih g hg γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact constantLab hE hW1 (L₀ := L₀) (P₀ := P₀) (hV _ ht) γ e q hq D (by rw [← e1]; exact hD) hqD
  | @pairR _ _ _ _ Γ l k k' L M₁ M₂ t C ht _ ih =>
    intro g hg γ e q hq D hD hqD
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact constantLab hE hW1 (L₀ := L₀) (P₀ := P₀) (hV _ ht) γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact ih g hg γ e q hq D (by rw [← e1]; exact hD) hqD
  | @lam _ _ _ _ Γ l L A P C φ _ ih =>
    intro g hg γ a q hq D hD hqD
    have := ih g hg (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD
    unfold At at this ⊢
    rwa [postD_wk] at this
  | @app _ _ _ _ Γ l L A P φ C _ v ih =>
    intro g hg γ q hq D hD hqD
    have hq' : q ∈ P.sat (γ, T.parts.val v γ) := hq
    rw [T.val_eq] at hq'
    exact ih g hg γ (I.val v γ) q hq' D (Finset.union_subset hD ((supp_val (I := I) v γ).trans hD)) hqD
  | @let_ _ _ _ _ Γ l L A P v C _ ih =>
    intro g hg γ q hq D hD hqD
    have := ih g hg (γ, I.val v γ) q ⟨hq, (T.val_eq v γ).symm⟩ D
      (by rw [supp_cons_val (I := I) v γ]; exact hD) hqD
    unfold At at this ⊢
    rwa [postD_wk] at this
  | @letpair _ _ _ _ Γ l L A B P v C _ ih =>
    intro g hg γ q hq D hD hqD
    have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ := by
      have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
          supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
        have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
          (I.val v γ).2
        rw [supp_cons] at this
        exact this
      rw [h0, Finset.union_assoc]
      have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
        (supp_prod _ _).symm
      rw [h1]
      exact Finset.union_eq_left.2 (supp_val (I := I) v γ)
    have := ih g hg ((γ, (I.val v γ).1), (I.val v γ).2) q ⟨hq, T.val_eq v γ⟩ D (by rw [e1]; exact hD) hqD
    unfold At at this ⊢
    rwa [postD_wk, postD_wk] at this
  | @caseL _ _ _ _ Γ l L A B P v C t ε _ ht ih =>
    intro g hg γ q hq D hD hqD
    have hs := supp_val (I := I) v γ
    unfold At
    simp only [eval]
    cases hv : I.val v γ with
    | inl a =>
      have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
        rwa [e2] at hs
      have := ih g hg (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
        (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
      unfold At at this
      rwa [postD_wk] at this
    | inr b =>
      have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
        rwa [e2] at hs
      have := constantReg hE hW1 (L₀ := L₀) (P₀ := P₀) (hV _ ht) (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
        (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
      unfold At at this
      rwa [postD_wk] at this
  | @caseR _ _ _ _ Γ l L A B P v t C ε ht _ ih =>
    intro g hg γ q hq D hD hqD
    have hs := supp_val (I := I) v γ
    unfold At
    simp only [eval]
    cases hv : I.val v γ with
    | inl a =>
      have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
        rwa [e2] at hs
      have := constantReg hE hW1 (L₀ := L₀) (P₀ := P₀) (hV _ ht) (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
        (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
      unfold At at this
      rwa [postD_wk] at this
    | inr b =>
      have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
        rwa [e2] at hs
      have := ih g hg (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
        (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
      unfold At at this
      rwa [postD_wk] at this
  | @fixL _ _ _ _ _ _ _ _ _ _ _ C t _ ht ih =>
    intro g hg
    exact fixLabels (fun w => funSupports_eval (g w) C) (fun _ => t.funSupports_den)
      (ih g hg) (constantLab hE hW1 (hV _ ht))
  | @fixR _ _ _ _ _ _ _ _ _ _ _ s C hs _ ih =>
    intro g hg
    exact fixLabels (fun _ => s.funSupports_den) (fun w => funSupports_eval (g w) C)
      (constantLab hE hW1 (hV _ hs)) (ih g hg)
  | @sletRegL _ _ _ _ _ _ _ _ _ _ C _ _ _ ht ih =>
    intro g hg γ q hm D hγ hp
    exact bindAt (fun w => funSupports_eval (g w) C γ) hγ
      (constantReg hE hW1 (hV _ ht) γ q hm D hγ hp) (ih g hg γ)
  | @sletRegR _ _ _ _ _ _ _ _ _ _ t _ ht _ ih =>
    intro g hg γ q hm D hγ hp
    exact bindAt (fun _ => t.funSupports_den γ) hγ
      (ih g hg γ q hm D hγ hp) (constantLab hE hW1 (hV _ ht) γ)
  | @sletLabL _ _ _ _ _ _ _ _ _ _ _ C _ _ ht ih =>
    intro g hg γ e q hm D hγ hp
    exact bindAt (fun w => funSupports_eval (g w) C γ) (Finset.subset_union_left.trans hγ)
      (constantLab hE hW1 (hV _ ht) γ e q hm D hγ hp) (ih g hg γ)
  | @sletLabR _ _ _ _ _ _ _ _ _ _ _ t _ ht _ ih =>
    intro g hg γ e q hm D hγ hp
    exact bindAt (fun _ => t.funSupports_den γ) (Finset.subset_union_left.trans hγ)
      (ih g hg γ e q hm D hγ hp) (constantLab hE hW1 (hV _ ht) γ)
  | @forkL _ _ _ _ _ _ _ P Q _ _ C t _ hP _ ht ih =>
    intro g hg
    refine forkRegions hW1 hP (ih g hg) (constantReg hE hW1 (hV _ ht)) ?_
      (fun w => supports_eval (g w) (.forkL P Q C t))
    intro w γ
    simp only [eval]
    refine (Tree.thrOp_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
    cases b <;> rfl
  | @forkR _ _ _ _ _ _ _ P Q _ _ t C _ hP ht _ ih =>
    intro g hg
    refine forkRegions hW1 hP (constantReg hE hW1 (hV _ ht)) (ih g hg) ?_
      (fun w => supports_eval (g w) (.forkR P Q t C))
    intro w γ
    simp only [eval]
    refine (Tree.thrOp_bind _ _ _).trans (congrArg _ (funext fun b => ?_))
    cases b <;> rfl
  | @op _ _ _ _ Γ l L f v e F C _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none)
      (CValidReg.op hE hW1 hI hL (Sg.sp f) (hSg f) v e (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @opFresh _ _ _ _ Γ l L f v e F C hf _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none)
      (CValidReg.opFresh hE hW1 hI hL (Sg.sp f) (hfr f hf) v e (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) id γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @inhale _ _ _ _ Γ l L A P F C _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none)
      (CValidReg.inhale hE hW1 (P := P) (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale A (P.fam γ))) id γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @exhale _ _ _ _ Γ l L A P F C e hdet _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none) (CValidReg.exhale hE hW1 e hdet (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.exhale A (P.fam γ))) id γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @observe _ _ _ _ Γ l L A P F C e hfun _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none) (CValidReg.observe hE hW1 e hfun (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) id γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @new _ _ _ _ Γ l L P C _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none)
      (CValidReg.new hE hW1 (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) I.new)
        (A := .base I.loc) (fun x : 𝔸 => I.ofName x) γ
        fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @join _ _ _ _ Γ l L Q F v C _ ih =>
    intro g hg
    exact seqU hE hW1 (φ := Fx.none) (CValidReg.join hW1 (CValidReg.retUnit _ _)) (ih g hg)
      (fun w γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join
        (T.tidN.nm (I.val v γ))) γ (eval (g w).run C γ)).symm)
      (fun w => supports_eval (g w) C)
  | @detach _ _ _ _ Γ l L Q F v C he _ ih =>
    intro g hg
    exact seqU hE hW1 (φ := Fx.none) (CValidReg.detach hW1 he (CValidReg.retUnit _ _)) (ih g hg)
      (fun w γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach
        (T.tidN.nm (I.val v γ))) γ (eval (g w).run C γ)).symm)
      (fun w => supports_eval (g w) C)
  | @newlock _ _ _ _ Γ l L B F C hprec _ ih =>
    intro g hg
    exact seq hE hW1 (φ := Fx.none)
      (CValidReg.newlock hW1 hprec (CValidReg.retVar _ _)) (ih g hg)
      (fun w γ => (bind_retVar (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (B.at γ))
        (A := .base T.lck) T.lckN.of γ fun a => eval (g w).run C (γ, a)).symm)
      (fun w => funSupports_eval (g w) (.lam C))
  | @acquire _ _ _ _ Γ l L B F v C m O x hx hx' _ ih =>
    intro g hg
    exact seqU hE hW1 (φ := Fx.none) (CValidReg.acquire hW1 (CValidReg.retUnit _ _)) (ih g hg)
      (fun w γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire
        (T.lckN.nm (I.val v γ))) γ (eval (g w).run C γ)).symm)
      (fun w => supports_eval (g w) C)
  | @release _ _ _ _ Γ l L B F v C m O x hx hx' _ ih =>
    intro g hg
    exact seqU hE hW1 (φ := Fx.none) (CValidReg.release hW1 (CValidReg.retUnit _ _)) (ih g hg)
      (fun w γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release
        (T.lckN.nm (I.val v γ))) γ (eval (g w).run C γ)).symm)
      (fun w => supports_eval (g w) C)
  | @destroy _ _ _ _ Γ l L B F v C _ ih =>
    intro g hg
    exact seqU hE hW1 (φ := Fx.none) (CValidReg.destroy hW1 (CValidReg.retUnit _ _)) (ih g hg)
      (fun w γ => (bind_retUnit (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy
        (T.lckN.nm (I.val v γ))) γ (eval (g w).run C γ)).symm)
      (fun w => supports_eval (g w) C)

end Proofs
end SSA.Ref.ContextHoles

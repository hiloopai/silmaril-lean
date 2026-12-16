module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaAssn.Thms
import Silmaril.Proofs.SSA.RefinedConcurrent.Fork

/-!
# Value substitution in revised typings

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
Adapts `Conc/MetaSubst` and `Conc/MetaAssn` at `711cf0c`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-! The induction adapts Krishnaswami's S3 proof (Conc/MetaSubst)
    to the revised typing judgment. -/

private def Reindexes (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r U ε => ∀ {Δ} (σ : Subst Γ Δ),
      Updated Sg 𝓔 Ax true false (.reg μ (L.substS σ) (r.subst σ) (U.substS σ) (𝓔.subst σ ε))
  | .lab (Γ := Γ) μ L t M => ∀ {Δ} (σ : Subst Γ Δ),
      Updated Sg 𝓔 Ax true false (.lab μ (L.substS σ) (t.subst σ) (M.substS σ))
  | .eqReg .. | .eqLab .. => True

set_option maxHeartbeats 1200000 in
private theorem reindex_step {j : CJudg T 𝓔} {c : CRule}
    (st : CStep Sg 𝓔 Ax (Reindexes Sg 𝓔 Ax) c j) (hc : inherited false c) :
    Reindexes Sg 𝓔 Ax j := by
  cases st
  all_goals try exact True.intro
  all_goals cases hc
  all_goals intro Δ σ
  case stoup => exact inherit_step (.stoup _) rfl
  case fst h => exact inherit_step (.fst _ (h σ)) rfl
  case snd h => exact inherit_step (.snd _ (h σ)) rfl
  case pair h g => exact inherit_step (.pair _ (h σ) (g σ)) rfl
  case top => exact inherit_step (.top _) rfl
  case fix h g => exact inherit_step (.fix (h σ) (g σ)) rfl
  case sletReg h g => exact inherit_step (.sletReg _ (h σ) (g σ)) rfl
  case sletLab h g => exact inherit_step (.sletLab _ (h σ) (g σ)) rfl
  case forgetLab h => exact inherit_step (.forgetLab (h σ)) rfl
  case forgetReg h => exact inherit_step (.forgetReg (h σ)) rfl
  case or h g => exact inherit_step (.or _ (h σ) (g σ)) rfl
  case conseq h e => exact consequence (h σ) (e.substS σ)
  case subEffectReg h e => exact sub_effect (h σ) (𝓔.le_subst σ e)
  case lam h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    have a := inherit_step (.lam _ t) rfl
    rwa [𝓔.fx_subst] at a
  case fixTotal ρ he hw h g =>
    have t := g σ.lift
    simp only [csubst, CTm.subst_wk] at t ⊢
    exact inherit_step (.fixTotal ρ he hw (h σ) t) rfl
  case meet h g =>
    simp only [csubst]
    exact inherit_step (.meet _ (h σ) (g σ)) rfl
  case frameLab h F =>
    simp only [csubst]
    exact inherit_step (.frameLab _ (h σ) (F.substS σ)) rfl
  case frameReg h F =>
    simp only [csubst]
    exact inherit_step (.frameReg _ (h σ) (F.substS σ)) rfl
  case exLab h =>
    have t := h σ.lift
    simp only [csubst, CTm.subst_wk] at t ⊢
    exact inherit_step (.exLab _ t) rfl
  case exReg h =>
    have t := h σ.lift
    simp only [csubst, CTm.subst_wk] at t ⊢
    exact inherit_step (.exReg _ t) rfl
  case thenReg h δ =>
    have t := inherit_step (.thenReg _ (h σ) (𝓔.subst σ δ)) rfl
    simpa only [csubst] using t
  case thenLab h δ =>
    have t := inherit_step (.thenLab _ (h σ) (𝓔.subst σ δ)) rfl
    simpa only [csubst] using t
  case roInv h e A F δ =>
    have t := inherit_step (.roInv _ (h σ) ((𝓔.pred_subst .ro σ _).2 e)
      (A.substS σ) (F.substS σ) (𝓔.subst σ δ)) rfl
    simpa only [csubst] using t
  case bot => simp only [csubst]; exact inherit_step (.bot _) rfl
  case abort v => simp only [csubst]; exact inherit_step (.abort _ (v.subst σ)) rfl
  case app h v e =>
    have t := h σ
    simp only [csubst] at t ⊢
    exact inherit_step (.app _ t (v.subst σ) (by rw [𝓔.fx_subst]; exact e)) rfl
  case let_ h =>
    have t := h σ.lift
    simp only [csubst] at t
    exact inherit_step (.let_ _ t) rfl
  case letpair h =>
    have t := h σ.lift.lift
    simp only [csubst] at t
    exact inherit_step (.letpair _ t) rfl
  case case h g =>
    have t := h σ.lift
    have s := g σ.lift
    simp only [csubst] at t s ⊢
    exact inherit_step (.case _ t s) rfl
  case op v e F r ε h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    exact inherit_step (.op _ (v.subst σ) (e.subst σ) t) rfl
  case opFresh v e F r ε hf h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    exact inherit_step (.opFresh _ (v.subst σ) (e.subst σ) hf
      (consequence t (Assn.and_fresh_substS _ σ))) rfl
  case new h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    exact inherit_step (.new _ (consequence t (Assn.and_fresh_substS _ σ))) rfl
  case inhale h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    exact inherit_step (.inhale t) rfl
  case inhaleTotal a h =>
    have t := h σ.lift
    simp only [csubst] at t ⊢
    exact inherit_step (.inhaleTotal (a.substS σ) t) rfl
  case join h =>
    have t := h σ
    simp only [csubst] at t ⊢
    exact inherit_step (.join t) rfl
  case joinTotal b h =>
    have t := h σ
    simp only [csubst] at t ⊢
    exact inherit_step (.joinTotal b t) rfl
  case detach e h =>
    have t := h σ
    simp only [csubst] at t ⊢
    exact inherit_step (.detach _ (fun _ => e _) t) rfl

private theorem live_subst {U : CAssn T Γ} {V : CAssn T Δ} (σ : Subst Γ Δ)
    (e : U.substS σ = V) {δ : I.env Δ} (h : (V.sat δ).Nonempty) :
    (U.sat (I.substEnv σ δ)).Nonempty := by
  subst V
  have h' : (U.sat (T.parts.substEnv σ δ)).Nonempty := h
  rwa [T.substEnv_eq] at h'

theorem child_subst (B Q : FmlIn T Γ) (F : CAssn T Γ) (σ : Subst Γ Δ) :
    (child true B Q F).substS σ = child true (B.subst σ) (Q.subst σ) (F.substS σ) := by
  simp only [child, ↓reduceIte, ceil_subst, csubst]
  rfl

private theorem reindexes {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax true false j) :
    Reindexes Sg 𝓔 Ax j := by
  induction d
  case step hc st _ ih => exact reindex_step (st.mono ih) hc
  all_goals try exact True.intro
  all_goals intro Δ σ
  case subLab e h => exact .subLab _ (h σ) (e.substS σ)
  case narrowReg e h => exact .narrowReg _ (h σ) (e.substS σ)
  case narrowLab e h => exact .narrowLab _ (h σ) (e.substS σ)
  case exhale e hd _ ih =>
    have h := ih σ.lift
    simp only [csubst] at h ⊢
    exact .exhale _ (e.subst σ) (fun δ p => by
      rw [RTm.fam_substS]
      exact hd _ (live_subst σ (by simp only [csubst]) p)) h
  case observe e hf _ ih =>
    have h := ih σ.lift
    simp only [csubst] at h ⊢
    exact .observe _ (e.subst σ) (fun δ p => by
      rw [RTm.fam_substS]
      exact hf _ (live_subst σ (by simp only [csubst]) p)) h
  case fork hp _ _ ih ih' =>
    have c := ih σ
    have p := ih' σ.lift
    simp only [child_subst, csubst] at c p ⊢
    exact .fork (fun _ e => hp _ (live_subst σ (by simp only [csubst]) e)) c p
  case forkTotal hp hh _ _ ih ih' =>
    have c := ih σ
    have p := ih' σ.lift
    simp only [child_subst, csubst] at c p ⊢
    exact .forkTotal (fun _ e => hp _ (live_subst σ (by simp only [csubst]) e))
      (fun _ e => hh _ (live_subst σ (by simp only [csubst]) e)) c p
  case newlock hp hh _ ih =>
    have t := ih σ.lift
    simp only [csubst] at t ⊢
    exact .newlock _ (fun _ e => hp _ (live_subst σ (by simp only [csubst]) e))
      (fun hn _ e => hh hn _ (live_subst σ (by simp only [csubst]) e)) t
  case acquire b _ ih =>
    have t := ih σ
    simp only [csubst] at t ⊢
    exact .acquire _ b t
  case acquire1 b _ ih =>
    have t := ih σ
    simp only [csubst] at t ⊢
    exact .acquire1 _ b t
  case release b _ ih =>
    have t := ih σ
    simp only [csubst] at t ⊢
    exact .release _ (fun hn _ => b hn _) t
  case destroy ih =>
    have t := ih σ
    simp only [csubst] at t ⊢
    exact .destroy _ t

variable {μ : Mode} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {r : CTm T Γ l .reg}
  {U : CAssn T Γ} {ε : 𝓔.E Γ}

theorem reindex_region (d : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (σ : Subst Γ Δ) :
    Updated Sg 𝓔 Ax true false (.reg μ (L.substS σ) (r.subst σ) (U.substS σ) (𝓔.subst σ ε)) :=
  reindexes d σ

theorem reindex_label {t : CTm T Γ l (.lab k)} (d : Updated Sg 𝓔 Ax true false (.lab μ L t M))
    (σ : Subst Γ Δ) :
    Updated Sg 𝓔 Ax true false (.lab μ (L.substS σ) (t.subst σ) (M.substS σ)) :=
  reindexes d σ

theorem weaken_region (d : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (A : S.Ty) :
    Updated Sg 𝓔 Ax true false (.reg μ (L.wk (A := A)) r.wk U.wk (𝓔.wk ε)) := by
  have h := reindex_region d (Subst.ofRen (Ren.wk (A := A)))
  rw [CTm.wk_eq_subst, 𝓔.wk_eq, Assn.wk_eq_ren, LTyR.wk_eq_ren]
  simpa only [Assn.substS_ofRen, LTyR.substS_ofRen] using h

end SSA.RefinedConcurrent.Proofs

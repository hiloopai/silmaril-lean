module

public import Silmaril.SSA.Conservativity.Elimination
import Silmaril.Proofs.SSA.Conservativity.Sequential

public section

namespace SSA.Conservativity.Sequential.Proofs

open Ref Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

private theorem drop_iff {A : S.Ty} {r : RTm I (A :: Γ) l .reg} {u : Reg S Γ l} :
    ((erase r).bind fun v => v.pren PRen.str) = some u ↔ erase r = some u.wk := by
  simp only [Option.bind_eq_some_iff, LTm.pren_str_eq_some_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem erase_subst {Δ : Ctx S} {r : RTm I Γ l p} {u : LTm S Γ l p}
    (h : erase r = some u) (σ : Subst Γ Δ) : erase (r.subst σ) = some (u.subst σ) := by
  induction r generalizing Δ with
  | inhale A Q r ih | exhale A Q r ih | observe A Q r ih | new r ih =>
    simp only [RTm.subst, erase, drop_iff] at h ⊢
    rw [← LTm.wk_subst_lift]
    exact ih h σ.lift
  | pair _ _ ih ik | fix _ _ ih ik | case _ _ _ ih ik | slet _ _ ih ik =>
    simp only [erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, _, hy, rfl⟩ := h
    simp only [RTm.subst, erase, ih hx, ik hy, Option.bind_some, Option.map_some, LTm.subst]
  | fst _ ih | snd _ ih | lam _ ih | app _ _ ih | let_ _ _ ih | op _ _ _ ih | letpair _ _ ih =>
    simp only [erase, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    simp only [RTm.subst, erase, ih hx, Option.map_some, LTm.subst]
  | stoup | top | abort _ => cases Option.some.inj h; rfl
  | par => simp [erase] at h

theorem erase_ren {Δ : Ctx S} {r : RTm I Γ l p} {u : LTm S Γ l p}
    (h : erase r = some u) (ρ : Ren Γ Δ) : erase (r.ren ρ) = some (u.ren ρ) := by
  induction r generalizing Δ with
  | inhale A Q r ih | exhale A Q r ih | observe A Q r ih | new r ih =>
    simp only [RTm.ren, erase, drop_iff] at h ⊢
    rw [← LTm.wk_ren_lift]
    exact ih h ρ.lift
  | pair _ _ ih ik | fix _ _ ih ik | case _ _ _ ih ik | slet _ _ ih ik =>
    simp only [erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, _, hy, rfl⟩ := h
    simp only [RTm.ren, erase, ih hx, ik hy, Option.bind_some, Option.map_some, LTm.ren]
  | fst _ ih | snd _ ih | lam _ ih | app _ _ ih | let_ _ _ ih | op _ _ _ ih | letpair _ _ ih =>
    simp only [erase, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    simp only [RTm.ren, erase, ih hx, Option.map_some, LTm.ren]
  | stoup | top | abort _ => cases Option.some.inj h; rfl
  | par => simp [erase] at h

variable {L : LTyR I Γ l} {P : Assn I Γ} {r s : RTm I Γ l .reg}

theorem delete_erase {u : Reg S Γ l} (h : Delete Sg E L r s P) (he : erase s = some u) :
    erase r = some u := by
  cases h with
  | observe e _ _ hx =>
    have hy := erase_subst hx ((Subst.id _).cons e)
    have eq := Option.some.inj (hy.symm.trans he)
    rw [← (LTm.subst₁_wk _ e).symm.trans eq]
    exact drop_iff.mpr hx
  | new => exact drop_iff.mpr (erase_ren he _)
  | cancel | havoc =>
    exact drop_iff.mpr (drop_iff.mpr (erase_ren (erase_ren he _) _))
  | freshCancel =>
    exact drop_iff.mpr (drop_iff.mpr (drop_iff.mpr (erase_ren (erase_ren (erase_ren he _) _) _)))
  | @replace A P F Q c r =>
    have hx := erase_ren (erase_ren (erase_ren he (Ren.wk (A := A)))
      (Ren.wk (A := .unit)).lift) (Ren.wk (A := .base I.loc)).lift
    rw [LTm.wk_ren_lift, LTm.wk_ren_lift] at hx
    exact drop_iff.mpr (drop_iff.mpr (drop_iff.mpr hx))

theorem delete_der {ε ε' : E.E Γ} (h : Delete Sg E L r s P) (hr : Der Sg E (.reg .part L r P ε))
    (hs : Der Sg E (.reg .part L s P ε')) : Der Sg E (.eqReg L r s P) := by
  cases h with
  | observe e hf hp _ => exact .observeLaw e _ hf hp hr hs
  | new _ => exact .newDiscard _ hr hs
  | cancel _ ha hd => exact .inhaleExhale _ ha hd hr hs
  | freshCancel _ ha hd => exact .newInhaleExhale _ ha hd hr hs
  | havoc _ hp => exact .exhaleInhale _ hp hr hs
  | replace c t hc nb ro hp hn surj ht =>
    exact .transReg (.symmReg (.replace s.wk hc nb hp hn surj ht hr))
      (.discard s (.frameReg hc _) ro ht hs)

theorem eliminates {t : RTm I Γ l p} {u : LTm S Γ l p} {M : Result I Γ p}
    (h : Eliminates Sg E L t u M) : erase t = some u ∧ Der Sg E (comparison E L t u M) := by
  induction h with
  | realReg ht => exact ⟨erase_embed _, .reflReg ht⟩
  | realLab ht => exact ⟨erase_embed _, .reflLab ht⟩
  | step ht ha hb _ ih => exact ⟨delete_erase ht ih.1, .transReg (delete_der ht ha hb) ih.2⟩
  | fst _ ih => exact ⟨by simp [erase, ih.1], .congFst ih.2⟩
  | snd _ ih => exact ⟨by simp [erase, ih.1], .congSnd ih.2⟩
  | pair _ _ ih ik => exact ⟨by simp [erase, ih.1, ik.1], .congPair ih.2 ik.2⟩
  | fix _ _ ih ik => exact ⟨by simp [erase, ih.1, ik.1], .congFix ih.2 ik.2⟩
  | lam _ _ ih => exact ⟨by simp [erase, ih.1], .congLam ih.2⟩
  | app _ _ ih => exact ⟨by simp [erase, ih.1], .congApp ih.2 (fun _ => rfl)⟩
  | let_ _ _ ih => exact ⟨by simp [erase, ih.1], .congLet (fun _ => rfl) ih.2⟩
  | letpair _ _ ih => exact ⟨by simp [erase, ih.1], .congLetpair (fun _ => rfl) ih.2⟩
  | case _ _ _ ih ik =>
    exact ⟨by simp [erase, ih.1, ik.1], .congCase (fun _ => rfl) ih.2 ik.2⟩
  | op _ e _ _ ih => exact ⟨by simp [erase, ih.1], .congOp e (fun _ => rfl) ih.2⟩
  | @slet Γ l k p _ _ _ _ _ _ _ _ _ ih ik =>
    refine ⟨by simp [erase, ih.1, ik.1], ?_⟩
    cases p with
    | reg => exact .congSletReg ih.2 ik.2
    | lab _ => exact .congSletLab ih.2 ik.2
  | conseq _ hp ih => exact ⟨ih.1, .conseqEq ih.2 hp⟩

end SSA.Conservativity.Sequential.Proofs

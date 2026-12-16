module

public import Silmaril.SSA.Conservativity.Ghosts

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

theorem erase_subst {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (σ : Subst Γ Δ) : (r.subst σ).erase = some (u.subst σ) := by
  induction r generalizing Δ with
  | inhale A Q r ih | exhale A Q r ih | observe A Q r ih | new r ih =>
    simp only [CTm.subst, CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff,
      CTm.erase_observe_eq_some_iff, CTm.erase_new_eq_some_iff] at h ⊢
    rw [← LTm.wk_subst_lift]
    exact ih h σ.lift
  | pair _ _ ih ik | fix _ _ ih ik | case _ _ _ ih ik | slet _ _ ih ik =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, _, hy, rfl⟩ := h
    simp only [CTm.subst, CTm.erase, ih hx, ik hy, Option.bind_some, Option.map_some, LTm.subst]
  | fst _ ih | snd _ ih | lam _ ih | app _ _ ih | let_ _ _ ih | op _ _ _ ih | letpair _ _ ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    simp only [CTm.subst, CTm.erase, ih hx, Option.map_some, LTm.subst]
  | stoup | top | abort _ => cases Option.some.inj h; rfl
  | _ => simp [CTm.erase] at h

theorem erase_ren {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (ρ : Ren Γ Δ) : (r.ren ρ).erase = some (u.ren ρ) := by
  simpa only [CTm.subst_ofRen, LTm.subst_ofRen] using erase_subst h (Subst.ofRen ρ)

theorem erase_plug {Δ : Ctx S} {r s : CTm T Γ l .reg} (C : CCtx T Γ l Δ k p)
    (he : r.erase = s.erase) : (C.plug r).erase = (C.plug s).erase := by
  induction C <;> simp_all [CCtx.plug, CTm.erase]

variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r s : CTm T Γ l .reg}

private theorem deletes_law (h : Deletes P r s) :
    CLaw 𝓔 Ax (CDer Sg 𝓔 Ax) b L r s P := by
  cases h with
  | observe e hf hp _ => exact .observe e _ hf hp
  | new _ => exact .newDiscard _
  | cancel ha hd _ => exact .inhaleExhale _ ha hd
  | freshCancel ha hd _ => exact .newInhaleExhale _ ha hd

theorem deletes_erase (h : Deletes P r s) : r.erase = s.erase := by
  cases h with
  | observe e _ _ he =>
    rw [CTm.erase_observe_eq_some_iff.mpr he, erase_subst he]
    exact congrArg some (LTm.subst₁_wk _ e).symm
  | new he =>
    rw [he, CTm.erase_new_eq_some_iff]
    exact erase_ren he _
  | cancel _ _ he =>
    rw [he, CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff]
    exact erase_ren (erase_ren he _) _
  | freshCancel _ _ he =>
    rw [he, CTm.erase_new_eq_some_iff, CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff]
    exact erase_ren (erase_ren (erase_ren he _) _) _

theorem removes_sound (h : Removes Sg 𝓔 Ax L r s P) :
    r.erase = s.erase ∧ CDer Sg 𝓔 Ax (.eqReg b L r s P) := by
  induction h with
  | stay h => exact ⟨rfl, .reflReg h⟩
  | step h hr hs => exact ⟨deletes_erase h, .law' (deletes_law h) hr hs⟩
  | trans _ _ ih ik => exact ⟨ih.1.trans ik.1, .transReg ih.2 ik.2⟩
  | context hs hc _ ih => exact ⟨erase_plug _ ih.1, hc.cong_cDer hs ih.2⟩

theorem erasure (u : Reg S Γ l) (h : Removes Sg 𝓔 Ax L r (u.emb T) P) :
    r.erase = some u ∧ CDer Sg 𝓔 Ax (.eqReg b L r (u.emb T) P) := by
  obtain ⟨he, hd⟩ := removes_sound (b := b) h
  exact ⟨he.trans (CTm.erase_emb u), hd⟩

theorem erasure_in_label {Δ : Ctx S} {m : S.LTy} {K : LTyR T.parts Δ k} {M : LTyR T.parts Δ m}
    {C : CCtx T Γ l Δ k (.lab m)} {u : Lbl S Δ k m} {R : CRule → Prop}
    (hs : CLaw.SubstClosed 𝓔 Ax) (hc : CCtxDer Sg 𝓔 Ax R L P (.lab K C M))
    (h : Removes Sg 𝓔 Ax L r s P) (hu : C.plug s = u.emb T) :
    (C.plug r).erase = some u ∧ CDer Sg 𝓔 Ax (.eqLab b K (C.plug r) (u.emb T) M) := by
  obtain ⟨he, hd⟩ := removes_sound (b := b) h
  exact ⟨(erase_plug C he).trans (hu ▸ CTm.erase_emb u), hu ▸ hc.cong_cDer hs hd⟩

end SSA.Conservativity.Proofs

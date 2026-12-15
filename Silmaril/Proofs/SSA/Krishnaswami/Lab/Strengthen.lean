module

public import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Strengthen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace PRen

variable {Γ Δ : Ctx S} {A : S.Ty}

theorem Inv.proof_lift {ρ : Ren Γ Δ} {ρ' : PRen Δ Γ} (h : Inv ρ ρ') :
    Inv (ρ.lift (A := A)) ρ'.lift := by
  intro B x
  cases x with
  | z => rfl
  | s x => simp [Ren.lift, PRen.lift, h x]

theorem Sec.proof_lift {ρ' : PRen Δ Γ} {ρ : Ren Γ Δ} (h : Sec ρ' ρ) :
    Sec (ρ'.lift (A := A)) ρ.lift := by
  intro B x y hxy
  cases x with
  | z =>
    simp only [PRen.lift, Option.some.injEq] at hxy
    subst hxy
    rfl
  | s x =>
    simp only [PRen.lift, Option.map_eq_some_iff] at hxy
    obtain ⟨y', hy', rfl⟩ := hxy
    simp [Ren.lift, h x y' hy']

theorem proof_sec_str : Sec (str (Γ := Γ) (A := A)) Ren.wk := by
  intro B x y hxy
  cases x with
  | z => simp [str] at hxy
  | s x =>
    simp only [str, Option.some.injEq] at hxy
    subst hxy
    rfl

end PRen

theorem Tm.proof_pren_ren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (ρ' : PRen Δ Γ) (h : PRen.Inv ρ ρ') : (a.ren ρ).pren ρ' = some a := by
  induction a generalizing Δ with
  | var x => simp [Tm.ren, Tm.pren, h x]
  | pop p a ih => simp [Tm.ren, Tm.pren, ih ρ ρ' h]
  | eop f a ih => simp [Tm.ren, Tm.pren, ih ρ ρ' h]
  | let_ a b iha ihb => simp [Tm.ren, Tm.pren, iha ρ ρ' h, ihb _ _ h.proof_lift]
  | unit => rfl
  | pair a b iha ihb => simp [Tm.ren, Tm.pren, iha ρ ρ' h, ihb ρ ρ' h]
  | letpair a c iha ihc => simp [Tm.ren, Tm.pren, iha ρ ρ' h, ihc _ _ h.proof_lift.proof_lift]
  | inl a ih => simp [Tm.ren, Tm.pren, ih ρ ρ' h]
  | inr a ih => simp [Tm.ren, Tm.pren, ih ρ ρ' h]
  | case a b c iha ihb ihc =>
    simp [Tm.ren, Tm.pren, iha ρ ρ' h, ihb _ _ h.proof_lift, ihc _ _ h.proof_lift]
  | abort a ih => simp [Tm.ren, Tm.pren, ih ρ ρ' h]
  | iter a b iha ihb => simp [Tm.ren, Tm.pren, iha ρ ρ' h, ihb _ _ h.proof_lift]

theorem Tm.proof_ren_of_pren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ' : PRen Γ Δ)
    (ρ : Ren Δ Γ) (h : PRen.Sec ρ' ρ) (a' : Tm S ε Δ A) (ha : a.pren ρ' = some a') :
    a'.ren ρ = a := by
  induction a generalizing Δ with
  | var x =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    simp [Tm.ren, h x y hy]
  | pop p a ih =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [Tm.ren, ih ρ' ρ h b hb]
  | eop f a ih =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [Tm.ren, ih ρ' ρ h b hb]
  | let_ a b iha ihb =>
    simp only [Tm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨a₁, h₁, b₁, h₂, rfl⟩ := ha
    simp [Tm.ren, iha ρ' ρ h a₁ h₁, ihb _ _ h.proof_lift b₁ h₂]
  | unit =>
    simp only [Tm.pren, Option.some.injEq] at ha
    subst ha
    rfl
  | pair a b iha ihb =>
    simp only [Tm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨a₁, h₁, b₁, h₂, rfl⟩ := ha
    simp [Tm.ren, iha ρ' ρ h a₁ h₁, ihb ρ' ρ h b₁ h₂]
  | letpair a c iha ihc =>
    simp only [Tm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨a₁, h₁, c₁, h₂, rfl⟩ := ha
    simp [Tm.ren, iha ρ' ρ h a₁ h₁, ihc _ _ h.proof_lift.proof_lift c₁ h₂]
  | inl a ih =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [Tm.ren, ih ρ' ρ h b hb]
  | inr a ih =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [Tm.ren, ih ρ' ρ h b hb]
  | case a b c iha ihb ihc =>
    simp only [Tm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨a₁, h₁, b₁, h₂, c₁, h₃, rfl⟩ := ha
    simp [Tm.ren, iha ρ' ρ h a₁ h₁, ihb _ _ h.proof_lift b₁ h₂, ihc _ _ h.proof_lift c₁ h₃]
  | abort a ih =>
    simp only [Tm.pren, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [Tm.ren, ih ρ' ρ h b hb]
  | iter a b iha ihb =>
    simp only [Tm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨a₁, h₁, b₁, h₂, rfl⟩ := ha
    simp [Tm.ren, iha ρ' ρ h a₁ h₁, ihb _ _ h.proof_lift b₁ h₂]

namespace LTm

theorem proof_pren_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) (ρ : Ren Γ Δ)
    (ρ' : PRen Δ Γ) (h : PRen.Inv ρ ρ') : (t.ren ρ).pren ρ' = some t := by
  induction t generalizing Δ with
  | stoup => rfl
  | fst t ih => simp [LTm.ren, LTm.pren, ih ρ ρ' h]
  | snd t ih => simp [LTm.ren, LTm.pren, ih ρ ρ' h]
  | pair t s iht ihs => simp [LTm.ren, LTm.pren, iht ρ ρ' h, ihs ρ ρ' h]
  | top => rfl
  | lam r ih => simp [LTm.ren, LTm.pren, ih _ _ h.proof_lift]
  | fix s t ihs iht => simp [LTm.ren, LTm.pren, ihs ρ ρ' h, iht ρ ρ' h]
  | app t v ih => simp [LTm.ren, LTm.pren, ih ρ ρ' h, Tm.proof_pren_ren v ρ ρ' h]
  | let_ v r ih => simp [LTm.ren, LTm.pren, ih _ _ h.proof_lift, Tm.proof_pren_ren v ρ ρ' h]
  | op f v r ih => simp [LTm.ren, LTm.pren, ih _ _ h.proof_lift, Tm.proof_pren_ren v ρ ρ' h]
  | letpair v r ih => simp [LTm.ren, LTm.pren, ih _ _ h.proof_lift.proof_lift, Tm.proof_pren_ren v ρ ρ' h]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp [LTm.ren, LTm.pren, ih₁ _ _ h.proof_lift, ih₂ _ _ h.proof_lift, Tm.proof_pren_ren v ρ ρ' h]
  | abort v => simp [LTm.ren, LTm.pren, Tm.proof_pren_ren v ρ ρ' h]
  | slet t u iht ihu => simp [LTm.ren, LTm.pren, iht ρ ρ' h, ihu ρ ρ' h]

theorem proof_ren_of_pren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (t : LTm S Γ L P) (ρ' : PRen Γ Δ)
    (ρ : Ren Δ Γ) (h : PRen.Sec ρ' ρ) (t' : LTm S Δ L P) (ht : t.pren ρ' = some t') :
    t'.ren ρ = t := by
  induction t generalizing Δ with
  | stoup =>
    simp only [LTm.pren, Option.some.injEq] at ht
    subst ht
    rfl
  | fst t ih =>
    simp only [LTm.pren, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [LTm.ren, ih ρ' ρ h u hu]
  | snd t ih =>
    simp only [LTm.pren, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [LTm.ren, ih ρ' ρ h u hu]
  | pair t s iht ihs =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := ht
    simp [LTm.ren, iht ρ' ρ h u₁ h₁, ihs ρ' ρ h u₂ h₂]
  | top =>
    simp only [LTm.pren, Option.some.injEq] at ht
    subst ht
    rfl
  | lam r ih =>
    simp only [LTm.pren, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    simp [LTm.ren, ih _ _ h.proof_lift u hu]
  | fix s t ihs iht =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := ht
    simp [LTm.ren, ihs ρ' ρ h u₁ h₁, iht ρ' ρ h u₂ h₂]
  | app t v ih =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨u₁, h₁, v₁, h₂, rfl⟩ := ht
    simp [LTm.ren, ih ρ' ρ h u₁ h₁, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₂]
  | let_ v r ih =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨v₁, h₁, u₁, h₂, rfl⟩ := ht
    simp [LTm.ren, ih _ _ h.proof_lift u₁ h₂, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₁]
  | op f v r ih =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨v₁, h₁, u₁, h₂, rfl⟩ := ht
    simp [LTm.ren, ih _ _ h.proof_lift u₁ h₂, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₁]
  | letpair v r ih =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨v₁, h₁, u₁, h₂, rfl⟩ := ht
    simp [LTm.ren, ih _ _ h.proof_lift.proof_lift u₁ h₂, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₁]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨v₁, h₁, u₁, h₂, u₂, h₃, rfl⟩ := ht
    simp [LTm.ren, ih₁ _ _ h.proof_lift u₁ h₂, ih₂ _ _ h.proof_lift u₂ h₃, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₁]
  | abort v =>
    simp only [LTm.pren, Option.map_eq_some_iff] at ht
    obtain ⟨v₁, h₁, rfl⟩ := ht
    simp [LTm.ren, Tm.proof_ren_of_pren v ρ' ρ h v₁ h₁]
  | slet t u iht ihu =>
    simp only [LTm.pren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨u₁, h₁, u₂, h₂, rfl⟩ := ht
    simp [LTm.ren, iht ρ' ρ h u₁ h₁, ihu ρ' ρ h u₂ h₂]

end LTm

end SSA

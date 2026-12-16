module

public import Silmaril.SSA.BaseObservations.Shape.Defs

public section

namespace SSA.BaseObservations.Shape.Proofs

open Ref Conservativity.Sequential

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Δ Γ : Ctx S} {l : S.LTy} {p : S.CTy}

private theorem drop {A : S.Ty} {ρ : Ren Δ Γ} {r : RTm I (A :: Γ) l .reg}
    (h : ∃ u : Reg S Δ l, erase r = some (u.ren (ρ.comp Ren.wk))) :
    ∃ u : Reg S Δ l, ((erase r).bind fun v => v.pren PRen.str) = some (u.ren ρ) := by
  obtain ⟨u, e⟩ := h
  refine ⟨u, ?_⟩
  rw [e, ← LTm.ren_ren]
  exact LTm.pren_str_wk _

theorem erase_into (r : RTm I Γ l p) (ρ : Ren Δ Γ) (h : Uses r ρ) :
    ∃ u : LTm S Δ l p, erase r = some (u.ren ρ) := by
  induction r generalizing Δ with
  | stoup => exact ⟨.stoup, rfl⟩
  | top => exact ⟨.top, rfl⟩
  | fst _ ih =>
    obtain ⟨t, e⟩ := ih _ h
    exact ⟨.fst t, by rw [erase, e]; rfl⟩
  | snd _ ih =>
    obtain ⟨t, e⟩ := ih _ h
    exact ⟨.snd t, by rw [erase, e]; rfl⟩
  | lam _ ih =>
    obtain ⟨t, e⟩ := ih _ h
    exact ⟨.lam t, by rw [erase, e]; rfl⟩
  | pair _ _ ih jh =>
    obtain ⟨t, e⟩ := ih _ h.1
    obtain ⟨s, f⟩ := jh _ h.2
    exact ⟨.pair t s, by rw [erase, e, f]; rfl⟩
  | fix _ _ ih jh =>
    obtain ⟨t, e⟩ := ih _ h.1
    obtain ⟨s, f⟩ := jh _ h.2
    exact ⟨.fix t s, by rw [erase, e, f]; rfl⟩
  | slet _ _ ih jh =>
    obtain ⟨t, e⟩ := ih _ h.1
    obtain ⟨s, f⟩ := jh _ h.2
    exact ⟨.slet t s, by rw [erase, e, f]; rfl⟩
  | app _ _ ih =>
    obtain ⟨t, e⟩ := ih _ h.1
    obtain ⟨v, rfl⟩ := h.2
    exact ⟨.app t v, by rw [erase, e]; rfl⟩
  | let_ _ _ ih =>
    obtain ⟨t, e⟩ := ih _ h.2
    obtain ⟨v, rfl⟩ := h.1
    exact ⟨.let_ v t, by rw [erase, e]; rfl⟩
  | op f _ _ ih =>
    obtain ⟨t, e⟩ := ih _ h.2
    obtain ⟨v, rfl⟩ := h.1
    exact ⟨.op f v t, by rw [erase, e]; rfl⟩
  | letpair _ _ ih =>
    obtain ⟨t, e⟩ := ih _ h.2
    obtain ⟨v, rfl⟩ := h.1
    exact ⟨.letpair v t, by rw [erase, e]; rfl⟩
  | case _ _ _ ih jh =>
    obtain ⟨t, e⟩ := ih _ h.2.1
    obtain ⟨s, f⟩ := jh _ h.2.2
    obtain ⟨v, rfl⟩ := h.1
    exact ⟨.case v t s, by rw [erase, e, f]; rfl⟩
  | abort _ =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨.abort v, rfl⟩
  | inhale _ _ _ ih | exhale _ _ _ ih | observe _ _ _ ih | new _ ih =>
    exact drop (ih _ h)
  | par => exact h.elim

end SSA.BaseObservations.Shape.Proofs

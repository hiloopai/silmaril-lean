module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace ETm

variable {S : Sig} {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem proof_toL_eq_some {e : ETm S tid lck Γ L P} {u : LTm S Γ L P} (h : e.toL = some u) :
    e = u.toE tid lck := by
  induction e with
  | stoup => cases h; rfl
  | top => cases h; rfl
  | abort v => cases h; rfl
  | fst t ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    rw [ih ht]; rfl
  | snd t ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    rw [ih ht]; rfl
  | lam r ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    rw [ih hr]; rfl
  | app t v ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, rfl⟩ := h
    rw [ih ht]; rfl
  | let_ v r ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    rw [ih hr]; rfl
  | op f v r ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    rw [ih hr]; rfl
  | letpair v r ih =>
    simp only [toL, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    rw [ih hr]; rfl
  | pair t s iht ihs =>
    simp only [toL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, s', hs, rfl⟩ := h
    rw [iht ht, ihs hs]; rfl
  | fix s t ihs iht =>
    simp only [toL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨s', hs, t', ht, rfl⟩ := h
    rw [iht ht, ihs hs]; rfl
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [toL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, h₁, b, h₂, rfl⟩ := h
    rw [ih₁ h₁, ih₂ h₂]; rfl
  | slet t u iht ihu =>
    simp only [toL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t', ht, u', hu, rfl⟩ := h
    rw [iht ht, ihu hu]; rfl
  | fork _ _ => cases h
  | join _ _ => cases h
  | detach _ _ => cases h
  | newlock _ => cases h
  | acquire _ _ => cases h
  | release _ _ => cases h
  | destroy _ _ => cases h

end ETm

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

theorem proof_er_ren (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) : (t.ren ρ).er = t.er.ren ρ.val := by
  induction t generalizing Δ with
  | observe A Q r ih => exact ih ρ.liftG
  | _ => simp_all [CTm9BA.ren, CTm9BA.er, ETm.ren]

theorem proof_er_wk {A : S.Ty} (t : CTm9BA T Γ ξ l P) : (t.wk (A := A)).er = t.er.wk :=
  proof_er_ren t MRen.wkC

theorem proof_er_wkG {A : S.Ty} (t : CTm9BA T Γ ξ l P) : (t.wkG (A := A)).er = t.er := by
  rw [CTm9BA.wkG, proof_er_ren, MRen.wkG_val, ETm.ren_id]

theorem proof_er_ssubst (t : CTm9BA T Γ ξ l P) (θ : CTm9BA T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).er = t.er.ssubst θ.er := by
  induction t generalizing l₀ with
  | observe A Q r ih =>
    show (r.ssubst θ.wkG).er = r.er.ssubst θ.er
    rw [ih, proof_er_wkG]
  | _ => simp_all [CTm9BA.ssubst, CTm9BA.er, ETm.ssubst, proof_er_wk]

end CTm9BA

end Ref

end SSA

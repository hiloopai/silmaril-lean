module

public import Silmaril.SSA.KrishnaswamiDesignations.Sig.ETm.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/ETm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

namespace ETm

variable {S : Sig} {𝒩 : S.ThrDes} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

theorem proof_toL_eq_some {e : ETm 𝒩 Γ L P} {u : LTm S Γ L P} (h : e.toL = some u) :
    e = u.toDesignated 𝒩 := by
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

end SSA.Designated

module

public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

theorem proof_interpL_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) (u : LTm S Γ L P) :
    I.interpL (u.ren ρ) = I.lreidx (I.ren ρ) P (I.interpL u) := by
  induction u generalizing Δ with
  | stoup => simp [LTm.ren, interpL]
  | fst t ih => simp [LTm.ren, interpL, ih]
  | snd t ih => simp [LTm.ren, interpL, ih]
  | pair t s iht ihs => simp [LTm.ren, interpL, iht, ihs]
  | top => simp [LTm.ren, interpL]
  | lam r ih => simp [LTm.ren, interpL, ih]
  | fix s t ihs iht => simp [LTm.ren, interpL, ihs, iht, K.reidx_bind]
  | app t v ih => simp [LTm.ren, interpL, ih, interpP_ren]
  | let_ v r ih => simp [LTm.ren, interpL, ih, interpP_ren]
  | op f v r ih => simp [LTm.ren, interpL, ih, interpP_ren, K.reidx_bind]
  | letpair v r ih => simp [LTm.ren, interpL, ih, interpP_ren]
  | case v r₁ r₂ ih₁ ih₂ => simp [LTm.ren, interpL, ih₁, ih₂, interpP_ren]
  | abort v =>
    simp [LTm.ren, interpL, interpP_ren]
    exact (K.reidx_lift_abort _ _).symm
  | slet t u iht ihu =>
    rename_i P
    cases P <;> simp [LTm.ren, interpL, sbind, lreidx, iht, ihu, K.reidx_bind]

theorem proof_interpL_subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) (u : LTm S Γ L P) :
    I.interpL (u.subst σ) = I.lreidx (I.subst σ) P (I.interpL u) := by
  induction u generalizing Δ with
  | stoup => simp [LTm.subst, interpL]
  | fst t ih => simp [LTm.subst, interpL, ih]
  | snd t ih => simp [LTm.subst, interpL, ih]
  | pair t s iht ihs => simp [LTm.subst, interpL, iht, ihs]
  | top => simp [LTm.subst, interpL]
  | lam r ih => simp [LTm.subst, interpL, ih]
  | fix s t ihs iht => simp [LTm.subst, interpL, ihs, iht, K.reidx_bind]
  | app t v ih => simp [LTm.subst, interpL, ih, interpP_subst]
  | let_ v r ih => simp [LTm.subst, interpL, ih, interpP_subst]
  | op f v r ih => simp [LTm.subst, interpL, ih, interpP_subst, K.reidx_bind]
  | letpair v r ih => simp [LTm.subst, interpL, ih, interpP_subst]
  | case v r₁ r₂ ih₁ ih₂ => simp [LTm.subst, interpL, ih₁, ih₂, interpP_subst]
  | abort v =>
    simp [LTm.subst, interpL, interpP_subst]
    exact (K.reidx_lift_abort _ _).symm
  | slet t u iht ihu =>
    rename_i P
    cases P <;> simp [LTm.subst, interpL, sbind, lreidx, iht, ihu, K.reidx_bind]

theorem proof_interpL_ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} (u : LTm S Γ L P)
    (θ : Lbl S Γ L₀ L) :
    I.interpL (u.ssubst θ) = I.sbind P (I.interpL u) (I.interpL θ) := by
  induction u generalizing L₀ with
  | stoup => simp [LTm.ssubst, interpL, sbind]
  | fst t ih => simp [LTm.ssubst, interpL, sbind, ih, K.reidx_bind]
  | snd t ih => simp [LTm.ssubst, interpL, sbind, ih, K.reidx_bind]
  | pair t s iht ihs => simp [LTm.ssubst, interpL, sbind, iht, ihs, K.case_bind_wk]
  | top => simp [LTm.ssubst, interpL, sbind]
  | lam r ih => simp [LTm.ssubst, interpL, sbind, ih, proof_interpL_ren, lreidx]
  | fix s t ihs iht => simp [LTm.ssubst, interpL, sbind, ihs, K.bind_assoc, K.reidx_bind]
  | app t v ih => simp [LTm.ssubst, interpL, sbind, ih, K.reidx_bind]
  | let_ v r ih => simp [LTm.ssubst, interpL, sbind, ih, K.reidx_bind, proof_interpL_ren, lreidx]
  | op f v r ih => simp [LTm.ssubst, interpL, sbind, ih, K.bind_assoc, proof_interpL_ren, lreidx]
  | letpair v r ih => simp [LTm.ssubst, interpL, sbind, ih, K.reidx_bind, proof_interpL_ren, lreidx]
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [LTm.ssubst, interpL, sbind, ih₁, ih₂, proof_interpL_ren, lreidx, ren_wk]
    rw [← K.case_bind_wk]
    simp [K.reidx_bind]
  | abort v => exact K.hom_ext_of_zero (I.interpP v) _ _
  | slet t u iht ihu =>
    rename_i P
    cases P <;> simp [LTm.ssubst, interpL, sbind, iht, K.bind_assoc, K.reidx_bind]

end Interp

end SSA

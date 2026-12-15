module

public import Silmaril.SSA.Krishnaswami.Trans.Denot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Denot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

theorem proof_interpL_dispatch {K₀ : S.LTy} {Γ : Ctx S} (L : S.LTy) (v : Tm S .pure Γ L.erase)
    (t : Lbl S Γ K₀ L) :
    I.interpL (LTm.dispatch L v t) = K.reidx (lift (𝟙 _) (I.interpP v)) (I.interpL t) := by
  induction L generalizing Γ with
  | arr A => simp [LTm.dispatch, interpL]
  | prod L M ihL ihM =>
    simp [LTm.dispatch, interpL, ihL, ihM, interpL_ren, lreidx, interpP]
  | top => exact K.hom_ext_of_zero (I.interpP v) _ _

theorem proof_interp_D {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    I.ofExt P (I.interp u.D) = I.interpL u := by
  induction u with
  | stoup => simp [LTm.D, interp, interpL]
  | fst t ih => simp [LTm.D, interpL, ← ih, interp_subst, interpP, lift_fst_snd_comp]
  | snd t ih => simp [LTm.D, interpL, ← ih, interp_subst, interpP, lift_fst_snd_comp]
  | pair t s iht ihs => simp [LTm.D, interp, interpL, ← iht, ← ihs, interp_ren]
  | top => simp [LTm.D, interp, interpL]
  | lam r ih => simpa [LTm.D, interpL] using ih
  | fix s t ihs iht => simp [LTm.D, interp, interpL, ← ihs, ← iht, interp_ren]
  | app t v ih => simp [LTm.D, interpL, ← ih, interp_subst]
  | let_ v r ih => simp [LTm.D, interp, interpL, ← ih, interp_up]
  | op f v r ih => simp [LTm.D, interp, interpL, ← ih, interp_up]
  | letpair v r ih => simp [LTm.D, interp, interpL, ← ih, interp_up]
  | case v r₁ r₂ ih₁ ih₂ => simp [LTm.D, interp, interpL, ← ih₁, ← ih₂, interp_up]
  | abort v => simp [LTm.D, interp, interpL, interp_up]
  | @slet Γ L M P t u iht ihu =>
    cases P <;> simp [LTm.D, LTm.sletD, interp, interpL, sbind, ← iht, ← ihu, interp_ren]

theorem proof_interpL_Cren {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A)
    (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    I.interpL (a.Cren ρ r) = K.bind (K.reidx (I.ren ρ) (I.interp a)) (I.interpL r) := by
  induction a generalizing Δ L with
  | var x => simp [Tm.Cren, interp, interpL_subst, lreidx, interpP]
  | pop p a ih =>
    simp [Tm.Cren, interp, ih, interpL, interpL_ren, lreidx, interpP, K.reidx_bind, K.bind_assoc]
  | eop f a ih =>
    simp [Tm.Cren, interp, ih, interpL, interpL_ren, lreidx, interpP, K.reidx_bind, K.bind_assoc]
  | let_ a b iha ihb =>
    simp [Tm.Cren, interp, iha, ihb, interpL_ren, lreidx, K.reidx_bind, K.bind_assoc]
  | unit => simp [Tm.Cren, interp, interpL_subst, lreidx, interpP]
  | pair a b iha ihb =>
    simp [Tm.Cren, interp, iha, ihb, interpL, interpL_ren, lreidx, interpP, K.reidx_bind,
      K.bind_assoc]
  | letpair a b iha ihb =>
    simp [Tm.Cren, interp, iha, ihb, interpL, interpL_ren, lreidx, interpP, K.reidx_bind,
      K.bind_assoc]
  | inl a ih =>
    simp [Tm.Cren, interp, ih, interpL, interpL_ren, lreidx, interpP, K.reidx_bind, K.bind_assoc]
  | inr a ih =>
    simp [Tm.Cren, interp, ih, interpL, interpL_ren, lreidx, interpP, K.reidx_bind, K.bind_assoc]
  | case a b c iha ihb ihc =>
    simp [Tm.Cren, interp, iha, ihb, ihc, interpL, sbind, interpL_ren, lreidx, interpP,
      K.reidx_bind, K.bind_assoc, lift_fst_comp_snd]
  | abort a ih =>
    simp [Tm.Cren, interp, ih, interpL, interpP, K.reidx_bind, K.bind_assoc]
  | iter a b iha ihb =>
    simp [Tm.Cren, interp, iha, ihb, interpL, interpL_ren, lreidx, interpP, K.reidx_bind,
      K.bind_assoc, K.case_pure, lift_fst_comp_snd]

end Interp

end SSA

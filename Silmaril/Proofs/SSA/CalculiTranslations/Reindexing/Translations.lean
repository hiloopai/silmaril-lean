module

public import Silmaril.SSA.CalculiTranslations.Reindexing.Defs

/-!
# Reindexing suffices for the two translation squares

Adapted from Neel Krishnaswami's proofs in `Iter/SemSubst` and
`Trans/Denot`. Once D agrees, use syntactic substitution through D
to obtain both environment laws for the control interpreter.
-/

public section

namespace SSA.CalculiTranslations.Reindexing.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Operations

universe u v w w'

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {J : IndexedElgotFreyd.{w'} V} {I : Interp S J} {K : IndexedFreyd.{w} V}
  (F : Operations I K) {Γ Δ : Ctx S} {ε : Eff} {A : S.Ty} {L : S.LTy} {P : S.CTy}

attribute [local simp] comp_lift_assoc comp_toUnit Operations.pull_loop

theorem direct_original (a : Tm S ε Γ A) : (original I).direct a = I.interp a := by
  induction a <;> simp only [direct, Interp.interp, *] <;> rfl

theorem direct_ren (ρ : Ren Γ Δ) (a : Tm S ε Γ A) :
    F.direct (a.ren ρ) = K.reidx (I.ren ρ) (F.direct a) := by
  induction a generalizing Δ <;> simp [Tm.ren, direct, K.reidx_bind, *]

theorem direct_up : {Γ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    F.direct (v.up (ε := ε)) = K.pure (I.interpP v)
  | _, _, .var x => by simp [Tm.up, direct, Interp.interpP]
  | _, _, .pop p v => by simp [Tm.up, direct, Interp.interpP, direct_up v]
  | _, _, .let_ v w => by simp [Tm.up, direct, Interp.interpP, direct_up v, direct_up w]
  | _, _, .unit => by simp [Tm.up, direct, Interp.interpP]
  | _, _, .pair v w => by simp [Tm.up, direct, Interp.interpP, direct_up v, direct_up w]
  | _, _, .letpair v w => by simp [Tm.up, direct, Interp.interpP, direct_up v, direct_up w]
  | _, _, .inl v => by simp [Tm.up, direct, Interp.interpP, direct_up v]
  | _, _, .inr v => by simp [Tm.up, direct, Interp.interpP, direct_up v]
  | _, _, .case v w₁ w₂ => by
    simp [Tm.up, direct, Interp.interpP, direct_up v, direct_up w₁, direct_up w₂, K.case_pure]
  | _, _, .abort v => by simp [Tm.up, direct, Interp.interpP, direct_up v, K.abort_eq_pure]

theorem direct_subst (σ : Subst Γ Δ) (a : Tm S ε Γ A) :
    F.direct (a.subst σ) = K.reidx (I.subst σ) (F.direct a) := by
  induction a generalizing Δ <;> simp [Tm.subst, direct, direct_up, K.reidx_bind, *]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor
attribute [local simp] whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

theorem direct_D (t : LTm S Γ L P) : F.direct t.D = F.control t := by
  induction t
  case slet Γ L M P t u it iu =>
    cases P <;> simp [LTm.D, LTm.sletD, direct, Operations.control, direct_ren, it, iu]
  all_goals
    simp [LTm.D, direct, Operations.control, direct_subst, direct_ren, direct_up, Interp.interpP, lift_fst_snd_comp, *]

theorem control_ren (ρ : Ren Γ Δ) (t : LTm S Γ L P) :
    F.control (t.ren ρ) = K.reidx (I.ren (P.extRen ρ)) (F.control t) := by
  rw [← direct_D, LTm.D_ren, direct_ren, direct_D]

theorem control_subst (σ : Subst Γ Δ) (t : LTm S Γ L P) :
    F.control (t.subst σ) = K.reidx (I.subst (P.extSubst σ)) (F.control t) := by
  rw [← direct_D, LTm.D_subst, direct_subst, direct_D]

theorem dispatch (M : S.LTy) (v : Tm S .pure Γ M.erase) (t : Lbl S Γ L M) :
    F.control (LTm.dispatch M v t) = K.reidx (lift (𝟙 _) (I.interpP v)) (F.control t) := by
  induction M generalizing Γ with
  | arr => rfl
  | prod _ _ ih₁ ih₂ =>
    simp [LTm.dispatch, Operations.control, ih₁, ih₂, control_ren, CTy.extRen, Interp.interpP]
  | top => exact K.hom_ext_of_zero (I.interpP v) _ _

theorem control_Cren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    F.control (a.Cren ρ r) = K.bind (K.reidx (I.ren ρ) (F.direct a)) (F.control r) := by
  induction a generalizing Δ L <;>
    simp [Tm.Cren, direct, Operations.control, control_ren, control_subst, CTy.extRen, CTy.extSubst,
      Interp.interpP, K.reidx_bind, K.bind_assoc, K.case_pure, lift_fst_comp_snd, *]

/-- The uniformity square of §1.6, before assuming any iterator. -/
theorem carry_square (H : Freyd.{w} V) {G G' X Y : V} (u : G' ⟶ G) (g : H.Hom (G ⊗ X) (Y ⊕ₒ X)) :
    H.comp (carry H (H.reidx (u ▷ X) g))
      (H.J (Distributive.desc (Distributive.inl Y (G ⊗ X)) (u ▷ X ≫ Distributive.inr Y (G ⊗ X)))) =
      H.comp (H.J (u ▷ X)) (carry H g) := by
  rw [carry, H.bind_comp, ← H.J_comp, H.J_comp_eq_reidx, carry, H.reidx_bind, H.reidx_J]
  congr 2
  apply Distributive.case_ext <;> simp

end SSA.CalculiTranslations.Reindexing.Proofs

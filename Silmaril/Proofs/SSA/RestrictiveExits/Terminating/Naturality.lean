module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Transform
public import Silmaril.Proofs.SSA.RestrictiveExits.Structural

/-! # Renaming names and extending a frame -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (Carries residual_perm Framed)
variable {Sg : Specs I} {B : S.Ty}

-- Structural cases follow the partial precondition calculation.
theorem perm (π : FinPerm 𝔸) (u : CTm T Γ l p) (γ : I.env Γ) {C D : Family T (I.lab l)}
    (ok : Carries π C D) : Carries π (twp Sg B u γ C) (twp Sg B u (π • γ) D) := by
  induction u <;> intro x w h
  case stoup => exact ok _ _ h
  case fst t ih => exact ih γ ok (.inl x) w h
  case snd t ih => exact ih γ ok (.inr x) w h
  case pair t u it iu =>
    cases x with
    | inl x => exact it γ ok x w h
    | inr x => exact iu γ ok x w h
  case lam r ih => exact ih (γ, x) ok () w h
  case app t v ih =>
    simp only [twp, I.val_smul]
    exact ih γ ok (I.val v γ) w h
  case let_ v r ih =>
    simp only [twp, I.val_smul]
    exact ih (γ, I.val v γ) ok x w h
  case letpair v r ih =>
    simp only [twp, I.val_smul]
    exact ih ((γ, (I.val v γ).1), (I.val v γ).2) ok x w h
  case case v r s ir is =>
    simp only [twp, I.val_smul] at h ⊢
    cases hv : I.val v γ <;> rw [hv] at h
    · exact ir _ ok x w h
    · exact is _ ok x w h
  case abort v => exact (I.val v γ).elim
  case top => exact x.elim
  case slet t u it iu => exact iu γ (it γ ok) x w h
  case fix s t is it =>
    intro N pref
    let M := fun y => {v | π • v ∈ N (π • y)}
    have sends : Carries π M N := fun _ _ a => a
    apply h M
    intro y v hv
    exact pref _ (it γ (C := Sum.elim (twp Sg B s γ C) M)
      (D := Sum.elim (twp Sg B s (π • γ) D) N) (by
        rintro (i | i)
        · exact is γ ok i
        · exact sends i) y v hv)
  case op f v r ih =>
    obtain ⟨g, z, a, d, pre, post, j⟩ := h
    simp only [twp, I.val_smul]
    refine ⟨π • g, π • z, π • a, π • d, ?_, ?_, NomSepAlg.join_smul π j⟩
    · exact ⟨(Sg.sp f).pre_smul π _ _ _ pre.1,
        (congrArg (π • ·) pre.2.1).trans (NomSepAlg.smul_emp π), pre.2.2⟩
    · exact residual_perm π (fun y => ih (γ, y) ok ()) post
  all_goals trivial

theorem framed (t : CTm T Γ l p) (γ : I.env Γ) {d} {Q R : Family T (I.lab l)}
    (ok : Framed d Q R) : Framed d (twp Sg B t γ Q) (twp Sg B t γ R) := by
  induction t <;> intro x w h hw j
  case stoup => exact ok _ _ _ hw j
  case fst t ih => exact ih γ ok (.inl x) _ _ hw j
  case snd t ih => exact ih γ ok (.inr x) _ _ hw j
  case pair t u it iu =>
    cases x with
    | inl x => exact it γ ok x _ _ hw j
    | inr x => exact iu γ ok x _ _ hw j
  case lam r ih => exact ih (γ, x) ok () _ _ hw j
  case app t v ih => exact ih γ ok (I.val v γ) _ _ hw j
  case let_ v r ih => exact ih _ ok x _ _ hw j
  case letpair v r ih => exact ih _ ok x _ _ hw j
  case case v r s ir is =>
    simp only [twp] at hw ⊢
    cases hv : I.val v γ <;> rw [hv] at hw
    · exact ir _ ok x _ _ hw j
    · exact is _ ok x _ _ hw j
  case abort v => exact (I.val v γ).elim
  case top => exact x.elim
  case slet t u it iu => exact iu γ (it γ ok) x _ _ hw j
  case fix s t is it =>
    intro N pref
    let M := fun y => {v | ∀ u, Join v d u → u ∈ N y}
    have sends : Framed d M N := fun _ _ u a i => a u i
    refine hw M ?_ h j
    intro y v hv u hu
    exact pref _ (it γ (Q := Sum.elim (twp Sg B s γ Q) M)
      (R := Sum.elim (twp Sg B s γ R) N) (by
        rintro (i | i)
        · exact is γ ok i
        · exact sends i) y v u hv hu)
  case op f v r ih =>
    obtain ⟨g, z, a, c, ha, hc, hj⟩ := hw
    obtain ⟨cd, hcd, hj'⟩ := join_assoc hj j
    refine ⟨g, z, a, cd, ha, ?_, hj'⟩
    intro y hy b hb u hu
    obtain ⟨bc, hbc, hj''⟩ := join_assoc' hu hcd
    exact ih (γ, y) ok () _ _ (hc y hy b hb bc hbc) hj''
  all_goals trivial

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments

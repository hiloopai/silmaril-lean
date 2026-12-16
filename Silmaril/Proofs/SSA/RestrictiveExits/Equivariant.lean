module

public import Silmaril.Proofs.SSA.RestrictiveExits.Transform

/-! # Permutation action on preconditions and loop invariants -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

variable {Sg : Specs I} {B : S.Ty} (π : FinPerm 𝔸)

def Carries {X : Type} [SMul (FinPerm 𝔸) X] (C D : Family T X) : Prop :=
  ∀ x w, w ∈ C x → π • w ∈ D (π • x)

theorem residual_perm {f : S.EOp} {a : I.ty (S.esrc f)} {g : I.ty (Sg.sp f).G} {z : I.ty B}
    {C D : Family T (I.ty (S.etrg f))} (ok : Carries π C D) {d}
    (hd : d ∈ residual Sg B f a g z C) : π • d ∈ residual Sg B f (π • a) (π • g) (π • z) D := by
  intro x hx w hw h j
  have fresh (fr : Sg.fresh f) : Disjoint (supp (𝔸 := 𝔸) (π⁻¹ • x)) (supp z) := by
    have h := hx fr
    rw [← smul_inv_smul π x, supp_smul π, supp_smul π] at h
    exact (Finset.disjoint_map _).mp h
  have post : π⁻¹ • w ∈ liftS ((Sg.sp f).post a g (π⁻¹ • x)) := by
    have hv := (Sg.sp f).post_smul π⁻¹ _ _ _ _ hw.1
    rw [inv_smul_smul, inv_smul_smul] at hv
    exact ⟨hv, (congrArg (π⁻¹ • ·) hw.2.1).trans (NomSepAlg.smul_emp π⁻¹), hw.2.2⟩
  have hj := NomSepAlg.join_smul π⁻¹ j
  rw [inv_smul_smul] at hj
  simpa only [smul_inv_smul] using ok _ _ (hd _ fresh _ post _ hj)

theorem perm (u : CTm T Γ l p) (γ : I.env Γ) {C D : Family T (I.lab l)}
    (ok : Carries π C D) : Carries π (wp Sg B u γ C) (wp Sg B u (π • γ) D) := by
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
    simp only [wp, I.val_smul]
    exact ih γ ok (I.val v γ) w h
  case let_ v r ih =>
    simp only [wp, I.val_smul]
    exact ih (γ, I.val v γ) ok x w h
  case letpair v r ih =>
    simp only [wp, I.val_smul]
    exact ih ((γ, (I.val v γ).1), (I.val v γ).2) ok x w h
  case case v r s ir is =>
    simp only [wp, I.val_smul] at h ⊢
    cases hv : I.val v γ <;> rw [hv] at h
    · exact ir _ ok x w h
    · exact is _ ok x w h
  case abort v => exact (I.val v γ).elim
  case top => exact x.elim
  case slet t u it iu => exact iu γ (it γ ok) x w h
  case fix s t is it =>
    obtain ⟨M, hM, hw⟩ := h
    let N := fun y => {v | π⁻¹ • v ∈ M (π⁻¹ • y)}
    have sends : Carries π M N := by intro y v h; simpa [N] using h
    refine ⟨N, ?_, sends _ _ hw⟩
    have body := it γ (C := Sum.elim (wp Sg B s γ C) M)
      (D := Sum.elim (wp Sg B s (π • γ) D) N) (by
        rintro (y|y)
        · exact is γ ok y
        · exact sends y)
    intro y v h
    simpa only [smul_inv_smul] using body _ _ (hM _ h)
  case op f v r ih =>
    obtain ⟨g, z, a, d, pre, post, j⟩ := h
    simp only [wp, I.val_smul]
    refine ⟨π • g, π • z, π • a, π • d, ?_, ?_, NomSepAlg.join_smul π j⟩
    · exact ⟨(Sg.sp f).pre_smul π _ _ _ pre.1,
        (congrArg (π • ·) pre.2.1).trans (NomSepAlg.smul_emp π), pre.2.2⟩
    · exact residual_perm π (fun y => ih (γ, y) ok ()) post
  all_goals trivial

end Silmaril.SSA.RestrictiveExits.Proofs

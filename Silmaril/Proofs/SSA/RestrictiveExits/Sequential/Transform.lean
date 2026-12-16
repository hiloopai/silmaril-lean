module

public import Silmaril.SSA.RestrictiveExits.Sequential.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Transform

/-! Substitution, framing and equivariance for sequential preconditions. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (greatest_mono greatest_intro unroll diagonal sum_le)

variable {Sg : Specs I} {B : S.Ty}

theorem mono (t : RTm I Γ l p) (γ : I.env Γ) : Monotone (wp Sg B t γ) := by
  induction t <;> intro Q R h
  case stoup => exact h
  case fst t ih => exact fun x => ih γ h (.inl x)
  case snd t ih => exact fun x => ih γ h (.inr x)
  case pair t u it iu => exact sum_le (it γ h) (iu γ h)
  case lam r ih => exact fun x => ih (γ, x) h ()
  case fix s t is it => exact greatest_mono fun _ => it γ (sum_le (is γ h) le_rfl)
  case app t v ih => exact fun _ => ih γ h (I.val v γ)
  case let_ v r ih => exact ih _ h
  case letpair v r ih => exact ih _ h
  case case v r s ir is =>
    simp only [wp]; cases I.val v γ
    · exact ir _ h
    · exact is _ h
  case op f v r ih =>
    rintro _ _ ⟨g, z, w, d, pre, post, j⟩
    exact ⟨g, z, w, d, pre, fun x hx a ha b hb => ih (γ, x) h () (post x hx a ha b hb), j⟩
  case slet t u it iu => exact iu γ (it γ h)
  all_goals exact le_rfl

theorem wp_ren {Δ : Ctx S} (t : RTm I Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    wp Sg B (t.ren ρ) δ = wp Sg B t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [RTm.ren, wp, *, Model.val_ren, Model.renEnv_lift]
  rw [I.renEnv_lift, I.renEnv_lift]

theorem wp_subst {Δ : Ctx S} (t : RTm I Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    wp Sg B (t.subst σ) δ = wp Sg B t (I.substEnv σ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [RTm.subst, wp, *, Model.val_subst, Model.substEnv_lift]
  rw [I.substEnv_lift, I.substEnv_lift]

theorem wp_wk {A : S.Ty} (t : RTm I Γ l p) (γ : I.env Γ) (a : I.ty A) :
    wp Sg B t.wk (γ, a) = wp Sg B t γ := by rw [RTm.wk, wp_ren, Model.renEnv_wk]

theorem wp_ssubst (t : RTm I Γ l p) (s : RTm I Γ k (.lab l)) (γ : I.env Γ)
    (Q : Family W (I.lab k)) :
    wp Sg B (t.ssubst s) γ Q = wp Sg B t γ (wp Sg B s γ Q) := by
  induction t generalizing k <;> simp only [RTm.ssubst, wp, *, wp_wk]
  rw [wp_wk, wp_wk]

def Framed {X} (d : W) (Q R : Family W X) : Prop :=
  ∀ x w h, w ∈ Q x → Join w d h → h ∈ R x

theorem framed (t : RTm I Γ l p) (γ : I.env Γ) {d} {Q R : Family W (I.lab l)}
    (ok : Framed (𝔸 := 𝔸) d Q R) : Framed (𝔸 := 𝔸) d (wp Sg B t γ Q) (wp Sg B t γ R) := by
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
    simp only [wp] at hw ⊢
    cases hv : I.val v γ <;> rw [hv] at hw
    · exact ir _ ok x _ _ hw j
    · exact is _ ok x _ _ hw j
  case abort v => exact (I.val v γ).elim
  case top => exact x.elim
  case slet t u it iu => exact iu γ (it γ ok) x _ _ hw j
  case fix s t is it =>
    obtain ⟨M, hM, hw⟩ := hw
    let N := fun y => {v | ∃ a ∈ M y, Join a d v}
    have sends : Framed (𝔸 := 𝔸) d M N := fun _ _ _ h j => ⟨_, h, j⟩
    refine ⟨N, ?_, sends _ _ _ hw j⟩
    have body := it γ (Q := Sum.elim (wp Sg B s γ Q) M)
      (R := Sum.elim (wp Sg B s γ R) N) (by
        rintro (y|y)
        · exact is γ ok y
        · exact sends y)
    rintro y v ⟨a, ha, hj⟩
    exact body _ _ _ (hM _ ha) hj
  case op f v r ih =>
    obtain ⟨g, z, a, c, ha, hc, hj⟩ := hw
    obtain ⟨cd, hcd, hj'⟩ := join_assoc hj j
    refine ⟨g, z, a, cd, ha, ?_, hj'⟩
    intro y hy b hb u hu
    obtain ⟨bc, hbc, hj''⟩ := join_assoc' hu hcd
    exact ih (γ, y) ok () _ _ (hc y hy b hb bc hbc) hj''
  all_goals trivial

variable {Sg : Specs I} {B : S.Ty} (π : FinPerm 𝔸)

def Carries {X : Type} [SMul (FinPerm 𝔸) X] (C D : Family W X) : Prop :=
  ∀ x w, w ∈ C x → π • w ∈ D (π • x)

theorem residual_perm {f : S.EOp} {a : I.ty (S.esrc f)} {g : I.ty (Sg.sp f).G} {z : I.ty B}
    {C D : Family W (I.ty (S.etrg f))} (ok : Carries π C D) {d}
    (hd : d ∈ residual Sg B f a g z C) : π • d ∈ residual Sg B f (π • a) (π • g) (π • z) D := by
  intro x hx w hw h j
  have fresh (fr : Sg.fresh f) : Disjoint (supp (𝔸 := 𝔸) (π⁻¹ • x)) (supp z) := by
    have h := hx fr
    rw [← smul_inv_smul π x, supp_smul π, supp_smul π] at h
    exact (Finset.disjoint_map _).mp h
  have post : π⁻¹ • w ∈ ((Sg.sp f).post a g (π⁻¹ • x)) := by
    have hv := (Sg.sp f).post_smul π⁻¹ _ _ _ _ hw
    rwa [inv_smul_smul, inv_smul_smul] at hv
  have hj := NomSepAlg.join_smul π⁻¹ j
  rw [inv_smul_smul] at hj
  simpa only [smul_inv_smul] using ok _ _ (hd _ fresh _ post _ hj)

theorem perm (u : RTm I Γ l p) (γ : I.env Γ) {C D : Family W (I.lab l)}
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
    · exact (Sg.sp f).pre_smul π _ _ _ pre
    · exact residual_perm π (fun y => ih (γ, y) ok ()) post
  all_goals trivial

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs

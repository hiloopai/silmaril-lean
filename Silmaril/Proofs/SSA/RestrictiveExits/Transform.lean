module

public import Silmaril.SSA.RestrictiveExits.Defs

/-! # Partial loops and substitution -/

public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

section Order

variable {X Y Z : Type} {f g : (X → Set Y) → X → Set Y}

theorem greatest_intro {q} (hq : q ≤ f q) : q ≤ greatest f :=
  fun _ _ h => ⟨q, hq, h⟩

theorem greatest_mono (h : ∀ q, f q ≤ g q) : greatest f ≤ greatest g := by
  rintro _ _ ⟨q, hq, hw⟩
  exact ⟨q, hq.trans (h q), hw⟩

theorem unroll (h : Monotone f) : greatest f = f (greatest f) := by
  have hf : greatest f ≤ f (greatest f) := by
    rintro _ _ ⟨q, hq, hw⟩
    exact (hq.trans (h (greatest_intro hq))) _ hw
  exact le_antisymm hf (greatest_intro (h hf))

theorem diagonal (d : (X → Set Y) → (X → Set Y) → X → Set Y)
    (h : ∀ a b c e, a ≤ b → c ≤ e → d a c ≤ d b e) :
    greatest (fun x => greatest (d x)) = greatest (fun x => d x x) := by
  have hm : Monotone (fun x => greatest (d x)) :=
    fun _ _ he => greatest_mono fun _ => h _ _ _ _ he le_rfl
  have hn (a) : Monotone (d a) := fun _ _ he => h _ _ _ _ le_rfl he
  apply le_antisymm
  · let y := greatest (fun x => greatest (d x))
    have he : y = greatest (d y) := unroll hm
    have hh := unroll (hn y)
    rw [← he] at hh
    exact greatest_intro hh.le
  · rintro _ _ ⟨q, hq, hw⟩
    exact ⟨q, greatest_intro hq, hw⟩

theorem sum_le {a b : X → Set Y} {c d : Z → Set Y} (h : a ≤ b) (i : c ≤ d) :
    Sum.elim a c ≤ Sum.elim b d :=
  fun x => by cases x with | inl x => exact h x | inr x => exact i x

end Order

variable {Sg : Specs I} {B : S.Ty}

theorem mono (t : CTm T Γ l p) (γ : I.env Γ) : Monotone (wp Sg B t γ) := by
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

theorem wp_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    wp Sg B (t.ren ρ) δ = wp Sg B t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [CTm.ren, wp, *, Model.val_ren, Model.renEnv_lift]
  rw [I.renEnv_lift, I.renEnv_lift]

theorem wp_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    wp Sg B (t.subst σ) δ = wp Sg B t (I.substEnv σ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [CTm.subst, wp, *, Model.val_subst, Model.substEnv_lift]
  rw [I.substEnv_lift, I.substEnv_lift]

theorem wp_wk {A : S.Ty} (t : CTm T Γ l p) (γ : I.env Γ) (a : I.ty A) :
    wp Sg B t.wk (γ, a) = wp Sg B t γ := by rw [CTm.wk, wp_ren, Model.renEnv_wk]

theorem wp_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ)
    (Q : Family T (I.lab k)) :
    wp Sg B (t.ssubst s) γ Q = wp Sg B t γ (wp Sg B s γ Q) := by
  induction t generalizing k <;> simp only [CTm.ssubst, wp, *, wp_wk]
  rw [wp_wk, wp_wk]

end Silmaril.SSA.RestrictiveExits.Proofs

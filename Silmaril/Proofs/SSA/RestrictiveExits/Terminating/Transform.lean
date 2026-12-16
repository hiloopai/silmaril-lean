module

public import Silmaril.SSA.RestrictiveExits.Terminating.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Transform

/-! # The least fixed point and substitution -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (sum_le)

section Order

variable {X Y : Type} {f g : (X → Set Y) → X → Set Y}

theorem induction_le {q} (h : f q ≤ q) : least f ≤ q := fun _ _ t => t q h

theorem least_mono (h : ∀ q, f q ≤ g q) : least f ≤ least g :=
  fun _ _ t q j => t q ((h q).trans j)

theorem unroll (h : Monotone f) : least f = f (least f) := by
  have e : f (least f) ≤ least f := fun x w a M k => k _ (h (induction_le k) x a)
  exact le_antisymm (induction_le (h e)) e

theorem diagonal (d : (X → Set Y) → (X → Set Y) → X → Set Y)
    (h : ∀ a b c e, a ≤ b → c ≤ e → d a c ≤ d b e) :
    least (fun x => least (d x)) = least (fun x => d x x) := by
  have hm : Monotone (fun x => least (d x)) :=
    fun _ _ he => least_mono fun _ => h _ _ _ _ he le_rfl
  have hn (a) : Monotone (d a) := fun _ _ he => h _ _ _ _ le_rfl he
  apply le_antisymm
  · exact fun _ _ t q hq => t q (induction_le hq)
  · let y := least (fun x => least (d x))
    have he : y = least (d y) := unroll hm
    have hh := unroll (hn y)
    rw [← he] at hh
    exact induction_le hh.ge

end Order

-- Substitution follows the structural proof for the partial calculation.
variable {Sg : Specs I} {B : S.Ty}

theorem mono (t : CTm T Γ l p) (γ : I.env Γ) : Monotone (twp Sg B t γ) := by
  induction t <;> intro Q R h
  case stoup => exact h
  case fst t ih => exact fun x => ih γ h (.inl x)
  case snd t ih => exact fun x => ih γ h (.inr x)
  case pair t u it iu => exact sum_le (it γ h) (iu γ h)
  case lam r ih => exact fun x => ih (γ, x) h ()
  case fix s t is it => exact least_mono fun _ => it γ (sum_le (is γ h) le_rfl)
  case app t v ih => exact fun _ => ih γ h (I.val v γ)
  case let_ v r ih => exact ih _ h
  case letpair v r ih => exact ih _ h
  case case v r s ir is =>
    simp only [twp]; cases I.val v γ
    · exact ir _ h
    · exact is _ h
  case op f v r ih =>
    rintro _ _ ⟨g, z, w, d, pre, post, j⟩
    exact ⟨g, z, w, d, pre, fun x hx a ha b hb => ih (γ, x) h () (post x hx a ha b hb), j⟩
  case slet t u it iu => exact iu γ (it γ h)
  all_goals exact le_rfl

theorem twp_ren {Δ : Ctx S} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    twp Sg B (t.ren ρ) δ = twp Sg B t (I.renEnv ρ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [CTm.ren, twp, *, Model.val_ren, Model.renEnv_lift]
  rw [I.renEnv_lift, I.renEnv_lift]

theorem twp_subst {Δ : Ctx S} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : I.env Δ) :
    twp Sg B (t.subst σ) δ = twp Sg B t (I.substEnv σ δ) := by
  induction t generalizing Δ <;> funext Q <;>
    simp only [CTm.subst, twp, *, Model.val_subst, Model.substEnv_lift]
  rw [I.substEnv_lift, I.substEnv_lift]

theorem twp_wk {A : S.Ty} (t : CTm T Γ l p) (γ : I.env Γ) (a : I.ty A) :
    twp Sg B t.wk (γ, a) = twp Sg B t γ := by rw [CTm.wk, twp_ren, Model.renEnv_wk]

theorem twp_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : I.env Γ)
    (Q : Family T (I.lab k)) :
    twp Sg B (t.ssubst s) γ Q = twp Sg B t γ (twp Sg B s γ Q) := by
  induction t generalizing k <;> simp only [CTm.ssubst, twp, *, twp_wk]
  rw [twp_wk, twp_wk]


theorem partial_le (t : CTm T Γ l p) (γ : I.env Γ) (Q) :
    twp Sg B t γ Q ≤ wp Sg B t γ Q := by
  induction t
  case stoup => exact le_rfl
  case fst t ih => exact fun x => ih γ Q (.inl x)
  case snd t ih => exact fun x => ih γ Q (.inr x)
  case pair t u it iu => exact sum_le (it γ Q) (iu γ Q)
  case lam r ih => exact fun x => ih (γ, x) Q ()
  case fix s t is it =>
    refine induction_le ((it _ _).trans ?_)
    exact (Proofs.mono t γ (sum_le (is γ Q) le_rfl)).trans
      (Proofs.unroll (fun _ _ h => Proofs.mono t γ (sum_le le_rfl h))).ge
  case app t v ih => exact fun _ => ih γ Q (I.val v γ)
  case let_ v r ih => exact ih _ Q
  case letpair v r ih => exact ih _ Q
  case case v r s ir is =>
    simp only [wp, twp]; cases I.val v γ
    · exact ir _ Q
    · exact is _ Q
  case op f v r ih =>
    rintro _ _ ⟨g, z, w, d, pre, post, j⟩
    exact ⟨g, z, w, d, pre, fun x hx a ha b hb => ih (γ, x) Q () (post x hx a ha b hb), j⟩
  case slet t u it iu => exact (iu γ _).trans (Proofs.mono u γ (it γ Q))
  all_goals exact le_rfl

theorem forget {L : LTyR T.parts Γ l} {u : LTm S Γ l p} {M : Refinement T Γ p}
    (h : Admitted Sg B L u M) : Admits Sg B L (u.emb T) M :=
  fun γ => (h γ).trans (partial_le _ γ _)

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments

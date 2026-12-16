module

public import Silmaril.Proofs.SSA.MorphismCompleteness.Observations

/-!
Auxiliary interpretation for Neel Krishnaswami's C3. The recursion
follows his `Ref.RTm.den`. We also record a finite graph witnessing
divergence. Parallel threads are opaque to the control rules.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

/-- Only the returns of a primitive prefix are used. -/
def atom {X : Type} [Nominal ℕ X] (c : model.T X) : Obs X := ⟨Returns c, False⟩

abbrev Seen (l : sig.LTy) : sig.CTy → Type
  | .lab k => model.lab k → Obs (model.lab l)
  | .reg => Obs (model.lab l)

noncomputable def see : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} →
    RTm model Γ l p → model.env Γ → Seen l p
  | _, _, _, .stoup, _ => Obs.ret
  | _, _, _, .fst t, γ => fun x => see t γ (.inl x)
  | _, _, _, .snd t, γ => fun x => see t γ (.inr x)
  | _, _, _, .pair t s, γ => Sum.elim (see t γ) (see s γ)
  | _, _, _, .top, _ => fun x => x.elim
  | _, _, _, .lam r, γ => fun a => see r (γ, a)
  | _, _, _, .fix s t, γ => fun x => (Obs.iter (see t γ) x).bind (see s γ)
  | _, _, _, .app t v, γ => see t γ (model.val v γ)
  | _, _, _, .let_ v r, γ => see r (γ, model.val v γ)
  | _, _, _, .op f v r, γ => (atom (model.act f (model.val v γ))).bind fun a => see r (γ, a)
  | _, _, _, .letpair v r, γ => see r ((γ, (model.val v γ).1), (model.val v γ).2)
  | _, _, _, .case v r s, γ => match model.val v γ with
    | .inl a => see r (γ, a)
    | .inr b => see s (γ, b)
  | _, _, _, .abort v, γ => (model.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun x => (see u γ x).bind (see t γ)
  | _, _, .reg, .slet t u, γ => (see u γ).bind (see t γ)
  | _, _, _, .inhale A P r, γ => (atom (model.inhale A (P.fam γ))).bind fun a => see r (γ, a)
  | _, _, _, .exhale A P r, γ => (atom (model.exhale A (P.fam γ))).bind fun a => see r (γ, a)
  | _, _, _, .observe A P r, γ => (atom (model.observe A (P.fam γ))).bind fun a => see r (γ, a)
  | _, _, _, .new r, γ => (atom model.new).bind fun a => see r (γ, model.ofName a)
  | _, _, _, .par r s u, γ =>
    (atom (model.sch.inter (r.den γ) (s.den γ))).bind fun p => see u ((γ, p.1), p.2)

variable {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {A B : sig.Ty}

theorem see_ren (t : RTm model Γ l p) (ρ : Ren Γ Δ) (γ : model.env Δ) :
    see (t.ren ρ) γ = see t (model.renEnv ρ γ) := by
  induction t generalizing Δ
  case slet t s a b => cases ‹sig.CTy› <;> simp only [RTm.ren, see, a, b]
  all_goals simp only [RTm.ren, see, *, RTm.den_ren, Model.val_ren, RTm.fam_ren]
  all_goals simp -index only [Model.renEnv_lift]

theorem see_subst (t : RTm model Γ l p) (σ : Subst Γ Δ) (γ : model.env Δ) :
    see (t.subst σ) γ = see t (model.substEnv σ γ) := by
  induction t generalizing Δ
  case slet t s a b => cases ‹sig.CTy› <;> simp only [RTm.subst, see, a, b]
  all_goals simp only [RTm.subst, see, *, RTm.den_subst, Model.val_subst, RTm.fam_substS]
  all_goals simp -index only [Model.substEnv_lift]

theorem see_wk (t : RTm model Γ l p) (γ : model.env Γ) (a : model.ty A) :
    see (t.wk (A := A)) (γ, a) = see t γ := by
  rw [RTm.wk, see_ren, Model.renEnv_wk]

theorem see_one (t : RTm model (A :: Γ) l p) (v : Tm sig .pure Γ A) (γ : model.env Γ) :
    see (t.subst₁ v) γ = see t (γ, model.val v γ) := by
  rw [RTm.subst₁, see_subst, Model.substEnv_cons, Model.substEnv_id]

theorem see_two (t : RTm model (B :: A :: Γ) l p) (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B)
    (γ : model.env Γ) : see (t.subst₂ v w) γ = see t ((γ, model.val v γ), model.val w γ) := by
  rw [RTm.subst₂, see_subst, Model.substEnv_cons, Model.substEnv_cons, Model.substEnv_id]

def compose (f : model.lab k → Obs (model.lab l)) : (q : sig.CTy) → Seen k q → Seen l q
  | .reg, a => a.bind f
  | .lab _, t => fun a => (t a).bind f

theorem see_stoup (t : RTm model Γ k p) (s : RTm model Γ l (.lab k)) (γ : model.env Γ) :
    see (t.ssubst s) γ = compose (see s γ) p (see t γ) := by
  induction t generalizing l
  case pair t u a b =>
    funext x
    cases x <;> simp only [RTm.ssubst, see, compose, a, b, Sum.elim_inl, Sum.elim_inr]
  case top => funext x; exact x.elim
  case abort v => exact (model.val v γ).elim
  case slet t u a b => cases ‹sig.CTy› <;> simp only [RTm.ssubst, see, compose, a, Obs.assoc]
  case «case» v t u a b =>
    simp only [RTm.ssubst, see, compose]
    cases model.val v γ <;> simp only [a, b, compose] <;> simp -index only [see_wk]
  all_goals simp only [RTm.ssubst, see, compose, *, Obs.ret_bind, Obs.assoc]
  all_goals simp -index only [see_wk]

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs

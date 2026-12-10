module

public import Silmaril.Logic.Isabelle.Logics.CTT.Rules

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CTT

variable {w red : Bool} {k : Kind}

set_option maxHeartbeats 1000000 in
theorem expr_quote_inj : Function.Injective (Expr.quote (w := w) (k := k)) := by
  intro x
  induction x <;> intro y h <;> cases y
  all_goals simp [Expr.quote] at h ⊢
  all_goals grind

theorem quote_inj : Function.Injective (Judgment.quote (w := w)) := by
  intro x y e
  cases x <;> cases y <;>
    simp_all [Judgment.quote, expr_quote_inj.eq_iff, (Quote.list_inj expr_quote_inj).eq_iff]

theorem erase_rename (x : Expr w k) (r : ℕ → ℕ) :
    (x.rename r).erase = x.erase.rename r := by
  induction x generalizing r <;> simp_all [Expr.rename, Expr.erase]

private theorem erase_lift (σ : ℕ → Term w) :
    Expr.erase ∘ Expr.liftSub σ = Expr.liftSub (Expr.erase ∘ σ) := by
  funext n
  cases n <;> simp [Expr.liftSub, Expr.erase, erase_rename]

theorem erase_subst (x : Expr w k) (σ : ℕ → Term w) :
    (x.subst σ).erase = x.erase.subst (Expr.erase ∘ σ) := by
  induction x <;> simp_all [Expr.subst, Expr.erase, erase_lift]

private theorem erase_one (x : Expr w k) (a : Term w) :
    (x.one a).erase = x.erase.one a.erase := by
  simp only [Expr.one, erase_subst]
  congr 1
  funext n
  cases n <;> rfl

private theorem erase_two (x : Expr w k) (a b : Term w) :
    (x.two a b).erase = x.erase.two a.erase b.erase := by
  simp only [Expr.two, erase_subst]
  congr 1
  funext n
  match n with | 0 | 1 | _ + 2 => rfl

private theorem erase_fibre (C : Ty w) (n : ℕ) (a : Term w) :
    (C.fibre n a).erase = C.erase.fibre n a.erase := by
  simp only [Expr.fibre, erase_subst]
  congr 1
  funext i
  cases i <;> rfl

private theorem erase_fn (A : Ty w) (b : Term w) :
    (Expr.fn A b).erase = Expr.fn A.erase b.erase := by cases w <;> rfl

private theorem erase_weaken (B : Ty w) (j : Judgment w) :
    (j.weaken B).erase = j.erase.weaken B.erase := by
  cases j <;> simp [Judgment.weaken, Judgment.erase, erase_rename]

theorem erase_step {r ps j} (s : Step w red r ps j) :
    Step false red r (ps.map Judgment.erase) j.erase := by
  cases s
  case weak => rw [erase_weaken]; exact .weak
  all_goals
    simp only [List.map_cons, List.map_nil, Judgment.erase, erase_fn,
      erase_one, erase_two, erase_fibre, erase_rename, Expr.erase]
    constructor
  assumption

theorem step_red {r ps j} (s : Step w red r ps j) : Step w true r ps j := by
  cases s <;> constructor
  rfl

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT

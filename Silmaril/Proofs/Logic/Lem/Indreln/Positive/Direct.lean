module

public import Silmaril.Logic.Lem.Indreln.Positive.Direct.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Proofs
open Core Binders
variable {T : TypeModel} {n m d l : Nat} {F : Fragment} {σ : Signature n m} {I : Telescope n}
  (M : Model F) (δ : TyEnv n) {Γ : Ctx n d} {a : Ty n}

private def Agree (k : Nat) (xs ys : @Env _ _ T δ Γ) := ∀ i, i.val < k → xs i = ys i

private theorem push {k} {xs ys : @Env _ _ T δ Γ} (h : Agree δ k xs ys) (v : Val δ a) :
    Agree δ (k+1) (xs.push v) (ys.push v) :=
  Fin.cases (fun _ => rfl) (fun i lt => h i (Nat.lt_of_succ_lt_succ lt))

private theorem extend_eq {k} {xs ys : @Env _ _ T δ Γ} (h : Agree δ k xs ys) {Δ : Ctx n l} (vs : Env δ Δ) :
    Agree δ (k+l) (extend xs vs) (extend ys vs) := by
  induction l generalizing k d with
  | zero => exact h
  | succ l ih =>
    rw [show k + (l+1) = k+1 + l by omega]
    exact ih (push δ h (vs 0)) (Fin.tail vs)

private theorem eval {k} {xs ys : @Env _ _ T δ Γ} (h : Agree δ k xs ys)
    (t : Term F Γ a) (ok : readsWithin k t) : t.eval M δ xs = t.eval M δ ys := by
  induction t generalizing k with
  | var i => exact h i (of_decide_eq_true ok)
  | global | bool => rfl
  | lam t ih => exact funext fun x => ih (push δ h x) ok
  | app f x hf hx =>
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Term.eval, hf h u, hx h v]

private def Below : (a : Ty n) → @Val _ T δ a → Val δ a → Prop
  | .bool, x, y => x = true → y = true
  | .arr _ b, f, g => ∀ x, Below b (f x) (g x)
  | _, x, y => x = y

private theorem below_refl (a : Ty n) (x : @Val _ T δ a) : Below δ a x x := by
  induction a <;> first | exact id | exact rfl | exact fun v => by apply_assumption

private theorem below_pred (ts : Ctx n d) (f g : @Val _ T δ (predTy ts))
    (h : ∀ xs, applyPred ts f xs = true → applyPred ts g xs = true) : Below δ (predTy ts) f g := by
  induction d with
  | zero => exact h (fun i => i.elim0)
  | succ d ih => exact fun x => ih _ (f x) (g x) (fun xs => h (consArg x xs))

private def Grows (xs ys : @Env _ _ T δ Γ) := ∀ i, Below δ (Γ i) (xs i) (ys i)

private theorem pushBelow {xs ys : @Env _ _ T δ Γ} (h : Grows δ xs ys) (v : Val δ a) :
    Grows δ (xs.push v) (ys.push v) := Fin.cases (below_refl δ a v) h

private theorem extendBelow {xs ys : @Env _ _ T δ Γ} (h : Grows δ xs ys) {Δ : Ctx n l} (vs : Env δ Δ) :
    Grows δ (extend xs vs) (extend ys vs) := by
  induction l generalizing d with
  | zero => exact h
  | succ l ih => exact ih (pushBelow δ h (vs 0)) (Fin.tail vs)

private theorem evalBelow {k} {xs ys : @Env _ _ T δ Γ} (h : Agree δ k xs ys) (g : Grows δ xs ys)
    (t : Term F Γ a) (ok : directReads k t) : Below δ a (t.eval M δ xs) (t.eval M δ ys) := by
  induction t generalizing k with
  | var i => exact g i
  | global | bool => exact below_refl δ _ _
  | lam t ih => exact fun x => ih (push δ h x) (pushBelow δ g x) ok
  | app f x hf hx =>
    obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Term.eval, eval M δ h _ v]
    exact hf h g u _

theorem direct (ds : Env δ I.types) (r : Clause F σ I) (ok : r.direct)
    {X Y : Relations T σ δ} (le : X ≤ Y) (ρ : Env δ r.locals.types) :
    (r.enabledAt M δ ds X ρ → r.enabledAt M δ ds Y ρ) ∧
      r.resultAt M δ ds X ρ = r.resultAt M δ ds Y ρ := by
  have h : Agree δ 0 (characteristic X) (characteristic Y) := fun _ lt => (Nat.not_lt_zero _ lt).elim
  have hs : relations (characteristic X) ≤ relations (characteristic Y) := by simpa using le
  have g : Grows δ (characteristic X) (characteristic Y) := fun i => below_pred δ _ _ _ (hs i)
  have eq := extend_eq δ (extend_eq δ h ds) ρ
  rw [Nat.zero_add] at eq
  obtain ⟨p, args⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨evalBelow M δ eq (extendBelow δ (extendBelow δ g ds) ρ) r.premise p,
    congrArg (Sigma.mk r.head.rel) (funext fun j => eval M δ eq _ (of_decide_eq_true args j))⟩

end Silmaril.Logic.Lem.Indreln.Positive.Proofs

module

public import Silmaril.Logic.Lem.Recursion.Spine.Defs
import Silmaril.Logic.Lem.Indreln.Binders.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core Indreln.Binders

variable {n d l : Nat} {F : Fragment} {a b t : Ty n} {Γ : Ctx n d} {Δ : Ctx n l}
  {I : TypeModel} {δ : TyEnv n}

theorem at_diagonal (p : Focus a t) (f : List (Val δ a) → Val δ t) (xs : List (Val δ a)) :
    p.At xs (p.diagonal f) (f xs) := by
  induction p with
  | here => rfl
  | next _ _ ih => exact fun x => ih (fun ys => f ys x)

theorem at_ext (p : Focus a t) {u v : Val δ t} (h : ∀ xs, p.At xs u v) : u = v := by
  induction p with
  | here => exact funext h
  | next _ _ ih => exact funext fun x => ih (fun xs => h xs x)

private theorem pull_push (r : Ren Γ Δ) (η : Env δ Δ) (x : Val δ b) :
    (r.push b).pull (η.push x) = (r.pull η).push x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem eval {pos : Focus a t} {c : Context F a t Γ Δ} {u : Term (F.sum (decl t)) Γ b}
    {v : Term F Δ b} {mode} (h : Uses pos c u v mode) (N : Model (F.sum (decl t))) (η : Env δ Δ)
    (ok : pos.At (c.tail.eval N δ (c.ren.pull η)) (N _ (.inr .fresh) δ)
      (c.answer.eval (N.reduct Hom.left) δ η)) :
    related (c.tail.eval N δ (c.ren.pull η)) mode
      (u.eval N δ (c.ren.pull η)) (v.eval (N.reduct Hom.left) δ η) := by
  induction h with
  | old c t => simp only [related, Term.eval_map, eval_rename]
  | recur c =>
    have hv : (self t).eval N δ (c.ren.pull η) = N _ (.inr .fresh) δ :=
      eq_of_heq (Ref.eval_term _ _ N δ _)
    rw [hv]; exact ok
  | lam _ ih =>
    apply funext
    intro x
    have h := ih (η.push x)
    simp only [Context.push, pull_push, eval_rename] at h
    exact h ok
  | app _ _ hf hu => exact congrArg₂ (fun f x => f x) (hf η ok) (hu η ok)
  | more _ _ hf hu =>
    have e := hu η ok
    dsimp only [related] at e
    dsimp only [Term.eval]
    rw [← e]
    exact hf η ok _
  | smaller _ _ hf hu =>
    have e := hu η ok
    dsimp only [related] at e
    dsimp only [Term.eval]
    rw [← e]
    exact hf η ok

end Silmaril.Logic.Lem.Recursion.Spine.Proofs

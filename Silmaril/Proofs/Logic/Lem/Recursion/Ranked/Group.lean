module

public import Silmaril.Logic.Lem.Recursion.Ranked.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Proofs
open Core Indreln.Binders
open Directives.Inline (shift)
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}
  (e : Arms F a c b) (M : Model F) (δ : TyEnv n)

theorem decreases (r : e.Rank M δ) : e.group.Decreases M (r.order).rel := by
  rintro ⟨i, x⟩
  change if e.stops M δ x then True else r.size (e.key M δ x) < r.size x ∧ ∀ _ : Val δ (.arr c b), True
  cases h : e.stops M δ x
  · exact ⟨r.decreases x h, fun _ => True.intro⟩
  · trivial

private theorem step (f : Table (sig a c b) δ Id) (i : Fin 1) (x : Val δ a) (y : Val δ c) :
    e.group.step M f ⟨i, x⟩ y =
      if e.stops M δ x then e.answer M δ x y else f ⟨0, e.key M δ x⟩ (e.accum M δ x y) := by
  let recFn := f ⟨0, e.key M δ x⟩
  let ρ := (emptyEnv δ).push x
  let ren := (shift (one a) (.arr c b)).push c
  change (if e.stops M δ x then e.answer M δ x
    else fun z => recFn ((rename ren e.update).eval M δ ((ρ.push recFn).push z))) y = _
  split
  · rfl
  · have hyp := eval_rename M δ e.update ren ((ρ.push recFn).push y)
    have env : ren.pull ((ρ.push recFn).push y) = ρ.push y := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [env] at hyp
    exact congrArg recFn hyp

theorem solves_iff (f : Table (sig a c b) δ Id) :
    e.group.Solves M f ↔ e.Equation M δ (fun x => f ⟨0, x⟩) := by
  constructor
  · intro h x y
    rw [← step e M δ f 0, h]
  · intro h
    funext ⟨i, x⟩
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    funext y
    exact (step e M δ f 0 x y).trans (h x y).symm

end Silmaril.Logic.Lem.Recursion.Ranked.Proofs

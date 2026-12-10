module

public import Silmaril.Logic.Lem.Recursion.Signed.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Signed.Proofs
open Core

theorem unique {α : Type} (z : α) (m d : α → α → α) {f : α → Int → α}
    (eq : f = step z m d f) (b : α) (e : Int) : f b e = run z m d b e := by
  rw [congrFun (congrFun eq b) e, step, run]
  split
  · rfl
  split
  · rw [unique z m d eq b (e - 1)]
  · rw [unique z m d eq b (e + 1)]
termination_by e.natAbs
decreasing_by all_goals omega

variable {F : Fragment} {a i : Ty 0} {D : TypeModel} {M : Model F} {h : @V D i = Int}
  {p : Program F a} {u : Body F a i}

theorem atInt_inj {f g : @V D (type a i)} (eq : atInt h f = atInt h g) : f = g := by
  funext b e
  simpa only [atInt, cast_cast, cast_eq] using congrFun (congrFun eq b) (cast h e)

theorem solves_iff (ok : p.Validates M h u) (f : @V D (type a i)) :
    f = unfoldBody M u f ↔ f = p.value M h := by
  have runEq : atInt h (p.value M h) =
      run (p.initial.value M Fin.elim0) (p.mul.value M Fin.elim0) (p.div.value M Fin.elim0) := by
    funext b e
    simp only [atInt, Program.value, cast_cast, cast_eq]
  constructor
  · intro eq
    apply atInt_inj (h := h)
    rw [runEq]
    exact funext fun b => funext fun e => unique _ _ _ ((congrArg (atInt h) eq).trans (ok f)) b e
  · intro eq
    subst f
    apply atInt_inj (h := h)
    rw [ok _, runEq]
    exact funext fun b => funext fun e => run.eq_1 _ _ _ b e

theorem valid_iff (ok : p.Validates M h u) (v : Model (Spine.decl (type a i))) :
    Valid u (M.sum v) ↔ v = p.table M h := by
  change v _ .fresh Fin.elim0 = unfoldBody M u (v _ .fresh Fin.elim0) ↔ _
  rw [solves_iff ok]
  refine ⟨fun eq => ?_, fun hv => hv ▸ rfl⟩
  funext s c δ
  cases c
  have hd : δ = Fin.elim0 := funext fun j => j.elim0
  subst δ
  exact eq

theorem map_solution (ok : p.Validates M h u) (f : @V D (type a i)) (hf : f = unfoldBody M u f)
    {α : Type} (view : @V D a → α) (z : α) (mul div : α → α → α)
    (initial : view (p.initial.value M Fin.elim0) = z)
    (pos : ∀ x y, view (p.mul.value M Fin.elim0 x y) = mul (view x) (view y))
    (neg : ∀ x y, view (p.div.value M Fin.elim0 x y) = div (view x) (view y))
    (b : @V D a) (e : Int) : view (atInt h f b e) = run z mul div (view b) e := by
  have eq := (congrArg (atInt h) hf).trans (ok f)
  rw [congrFun (congrFun eq b) e, run]
  simp only [step]
  split
  · exact initial
  split
  · rw [pos, map_solution ok f hf view z mul div initial pos neg b (e - 1)]
  · rw [neg, map_solution ok f hf view z mul div initial pos neg b (e + 1)]
termination_by e.natAbs
decreasing_by all_goals omega

end Silmaril.Logic.Lem.Recursion.Signed.Proofs

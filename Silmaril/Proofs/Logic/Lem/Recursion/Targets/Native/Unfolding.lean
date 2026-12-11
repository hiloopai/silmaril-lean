module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Arms

public section
namespace Silmaril.Logic.Lem.Recursion.Native.Proofs
open Core Ranked Indreln.Binders
variable {F : Fragment} {n : Nat} {a c b : Ty n} {D : TypeModel}
  (e : Arms F a c b) {M : Model F} {data : Hom Data.fragment F}
  (std : M.reduct data = Data.model) (δ : TyEnv n)

include std in
theorem operator_value (f : Val δ (.arr a (.arr c b))) (x : Val δ a) (y : Val δ c) :
    (e.operator data).value M δ f x y =
      if e.stops M δ x then e.answer M δ x y else f (e.key M δ x) (e.accum M δ x y) := by
  let insert : Ren Fin.elim0 (one (.arr a (.arr c b))) := fun i => i.elim0
  let both := (insert.push a).push c
  let key := (Directives.Inline.shift (one a) c).comp both
  let env := (((emptyEnv δ).push (a := .arr a (.arr c b)) f).push x).push y
  have hk : key.pull env = (emptyEnv δ).push x := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  have hb : both.pull env = ((emptyEnv δ).push x).push y := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  simp only [Arms.operator, Term.value, Term.eval, Term.eval_map, std, eval_rename]
  erw [hk, hb]
  rfl

include std in
theorem determines (all : e.group.Total M δ) {v : Val δ (.arr a (.arr c b))} (sol : e.Equation M δ v) :
    Determines (e.operator data) M δ v := by
  intro f
  constructor
  · intro h
    have eq : e.Equation M δ f := fun x y =>
      (congrFun (congrFun h x) y).trans (operator_value e std δ f x y)
    let table (u : Val δ (.arr a (.arr c b))) : Table (sig a c b) δ Id := fun k => u k.2
    have hf := all.solves_iff.mp ((e.solves_iff M δ (table f)).mpr eq)
    have hv := all.solves_iff.mp ((e.solves_iff M δ (table v)).mpr sol)
    exact funext fun x => congrFun (hf.trans hv.symm) ⟨0, x⟩
  · rintro rfl
    exact funext fun x => funext fun y => (sol x y).trans (operator_value e std δ _ x y).symm

end Silmaril.Logic.Lem.Recursion.Native.Proofs

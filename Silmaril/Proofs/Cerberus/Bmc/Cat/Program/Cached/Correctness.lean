module

public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Proofs.Cerberus.Bmc.Cat.Cached

open Silmaril.Cerberus.Bmc.Cat Silmaril.Cerberus.Bmc.Cat.Cached

private theorem freeze_eq {n : Nat} (r : Matrix n) : (freeze r).1 = r := by
  funext a b
  exact tabulate_apply _ _ _

private theorem close_eq {n : Nat} (r : Matrix n) (ks : List (Fin n)) :
    (close r ks).1 = r.closeThrough ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [close, freeze_eq, ih, Matrix.closeThrough]
    exact (freeze_eq _).symm

private theorem expr_eq {n : Nat} (η : Env n) (e : Expr (Matrix n)) :
    (expr η e).1 = e.eval η id := by
  cases e <;> simp [expr, Expr.eval, Matrix.plus, freeze_eq, close_eq]

private theorem binding_eq {n : Nat} (η : Env n) (e : Expr (Matrix n)) :
    (binding η e).1 = e.evalBinding η id := by
  unfold binding Expr.evalBinding
  rcases e.prepare with ⟨⟨hd, tl⟩, body⟩
  simp only [freeze_eq, expr_eq]
  exact (freeze_eq _).symm

private theorem check_eq {n : Nat} (η : Env n) : check η = η.evalCheck := by
  funext k e
  cases k <;> simp [check, Env.evalCheck, freeze_eq, close_eq, CheckKind.test, Matrix.acyclic, Matrix.plus]

private theorem extend_eq {n : Nat} (η : Env n) : extend η = Binding.extend (fun e => e.evalBinding η id) := by
  funext bs b
  simp only [extend, Binding.extend, binding_eq]

theorem evalBindings_eq {n : Nat} (η : Env n) (p : Program) : evalBindings η p = p.evalBindings η := by
  simp only [evalBindings, Program.evalBindings, Program.bindWith, extend_eq]

theorem evalChecks_eq {n : Nat} (η : Env n) (p : Program) : evalChecks η p = p.evalChecks η := by
  simp only [evalChecks, Program.evalChecks, Program.checkWith, evalBindings_eq, Program.evalBindings, check_eq]

theorem run_eq {n : Nat} (η : Env n) (p : Program) : run η p = p.run η := by
  simp only [run, Program.run, evalBindings_eq, check_eq]

end Silmaril.Proofs.Cerberus.Bmc.Cat.Cached

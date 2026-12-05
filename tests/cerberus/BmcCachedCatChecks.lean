module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

public section

namespace Silmaril.Tests.Cerberus.CachedCatChecks

open Silmaril.Cerberus.Bmc.Cat

-- Keep the materialized rows outside the query closure. In this toolchain
-- the ordinary function-returning tabulate is compiled with the query
-- arguments, so nested applications can rebuild the rows at every lookup.
@[noinline] private def freeze {n : Nat} (r : Matrix n) : Matrix n × Unit :=
  let rows := Vector.ofFn (fun a => Vector.ofFn (r a))
  (fun a b => rows[a.val][b.val], ())

private theorem freeze_eq {n : Nat} (r : Matrix n) : (freeze r).1 = r := by
  funext a b
  exact tabulate_apply _ _ _

private def close {n : Nat} (r : Matrix n) : List (Fin n) → Matrix n × Unit
  | [] => freeze r
  | k :: ks => freeze ((close r ks).1.through k)

private theorem close_eq {n : Nat} (r : Matrix n) (ks : List (Fin n)) :
    (close r ks).1 = r.closeThrough ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [close, freeze_eq, ih, Matrix.closeThrough]
    exact (freeze_eq _).symm

private def expr {n : Nat} (η : Env n) (e : Expr (Matrix n)) : Matrix n × Unit :=
  match e with
  | .simple s => freeze ((s.eval η id).guard η.active)
  | .plus s => close ((s.eval η id).guard η.active) (vertices n)
  | .star s =>
    let p := (close ((s.eval η id).guard η.active) (vertices n)).1
    freeze (fun a b => (η.active a && decide (a = b)) || p a b)

private theorem expr_eq {n : Nat} (η : Env n) (e : Expr (Matrix n)) :
    (expr η e).1 = e.eval η id := by
  cases e <;> simp [expr, Expr.eval, Matrix.plus, freeze_eq, close_eq]

private def binding {n : Nat} (η : Env n) (e : Expr (Matrix n)) : Matrix n × Unit :=
  let ((hd, tl), body) := e.prepare
  let raw := (expr η body).1
  freeze fun a b => hd.eval η a && tl.eval η b && raw a b

private theorem binding_eq {n : Nat} (η : Env n) (e : Expr (Matrix n)) :
    (binding η e).1 = e.evalBinding η id := by
  unfold binding Expr.evalBinding
  rcases e.prepare with ⟨⟨hd, tl⟩, body⟩
  simp only [freeze_eq, expr_eq]
  exact (freeze_eq _).symm

private def check {n : Nat} (η : Env n) (k : CheckKind) (e : SimpleExpr (Matrix n)) : Bool :=
  let r := (freeze ((e.eval η id).guard η.active)).1
  match k with
  | .acyclic => let p := (close r (vertices n)).1; (vertices n).all fun i => !(p i i)
  | k => k.test r

private theorem check_eq {n : Nat} (η : Env n) : check η = η.evalCheck := by
  funext k e
  cases k <;> simp [check, Env.evalCheck, freeze_eq, close_eq, CheckKind.test, Matrix.acyclic, Matrix.plus]

private def extend {n : Nat} (η : Env n) (bs : Bindings n) (b : Binding) : Except Error (Bindings n) := do
  if b.name == .ordinary "__bmc_hb" then throw .reservedName
  if (bs.lookup b.name).isSome then throw (.duplicateBinding b.name)
  let body ← b.body.resolve bs
  let snapshot := binding η body
  return (b.name, snapshot.1) :: bs

private theorem extend_eq {n : Nat} (η : Env n) : extend η = Binding.extend (fun e => e.evalBinding η id) := by
  funext bs b
  simp only [extend, Binding.extend, binding_eq]

/-- Same ordered ordinary checks (including errors), with eagerly cached matrices. -/
def evalChecks {n : Nat} (η : Env n) (p : Program) : Except Error (List Bool) := do
  let bs ← p.bindings.foldlM (extend η) []
  if (bs.lookup .hb).isNone then throw .missingHb
  p.constraints.mapM fun c => c.checkWith bs (check η)

theorem evalChecks_eq {n : Nat} (η : Env n) (p : Program) : evalChecks η p = p.evalChecks η := by
  simp only [evalChecks, Program.evalChecks, Program.checkWith, Program.bindWith, extend_eq, check_eq]
  cases p.bindings.foldlM (Binding.extend fun e => e.evalBinding η id) [] with
  | error => rfl
  | ok bs => cases h : (bs.lookup .hb).isNone <;> simp [Bind.bind, Except.bind, h] <;> rfl

end Silmaril.Tests.Cerberus.CachedCatChecks

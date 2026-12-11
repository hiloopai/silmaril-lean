module

public import Silmaril.Logic.Lem.Recursion.Signed.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality

/-! # Typed template of the original nested conditional and its recursive calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core Indreln.Binders
open Elaboration (IntOp)

variable {F : Fragment} {a i t : Ty 0} {D : TypeModel}

abbrev inputs (a i : Ty 0) := ((one (type a i)).push a).push i
def embed (a i : Ty 0) : Ren Fin.elim0 (inputs a i) := fun j => j.elim0

structure Operand (F : Fragment) (i t : Ty 0) where
  op : Closed F (.arr i (.arr i t))
  arg : Closed F i

def Operand.term (v : Operand F i t) : Term F (inputs a i) t :=
  .app (.app (rename (embed a i) v.op) (.var 0)) (rename (embed a i) v.arg)

structure Template (F : Fragment) (a i : Ty 0) extends Program F a where
  zero : Operand F i .bool
  pos : Operand F i .bool
  prev : Operand F i i
  next : Operand F i i

def branch (op : Closed F (type a a)) (k : Operand F i i) : Term F (inputs a i) a :=
  .app (.app (rename (embed a i) op) (.app (.app (.var 2) (.var 1)) k.term)) (.var 1)

def Template.term (q : Template F a i) (g : Hom Data.fragment F) : Body F a i :=
  let c := (Data.cond (Γ := inputs a i) a).map g
  .lam (.lam (.app (.app (.app c q.zero.term) (rename (embed a i) q.initial))
    (.app (.app (.app c q.pos.term) (branch q.mul q.prev)) (branch q.div q.next))))

def Template.Correct (q : Template F a i) (M : Model F) (h : @V D i = Int) : Prop :=
  (∀ x y, q.zero.op.value M Fin.elim0 x y = true ↔ x = y) ∧
  HEq (q.pos.op.value M Fin.elim0) IntOp.gt.run ∧
  HEq (q.prev.op.value M Fin.elim0) IntOp.sub.run ∧
  HEq (q.next.op.value M Fin.elim0) IntOp.add.run ∧
  cast h (q.zero.arg.value M Fin.elim0) = 0 ∧ cast h (q.pos.arg.value M Fin.elim0) = 0 ∧
  cast h (q.prev.arg.value M Fin.elim0) = 1 ∧ cast h (q.next.arg.value M Fin.elim0) = 1

end Silmaril.Logic.Lem.Recursion.Signed

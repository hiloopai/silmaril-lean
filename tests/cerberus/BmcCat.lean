module

import Silmaril.Cerberus.Bmc.Cat.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Closure.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Program.Defs
meta import Silmaril.Cerberus.Bmc.Cat.RC11.Defs

namespace Silmaril.Cerberus.Bmc.Cat.Tests

private def chain : Matrix 3 := fun a b => decide (a.val + 1 = b.val)

private def guardedChain : Env 3 where
  active a := a != 1
  visible _ := true
  set _ _ := false
  rel p := if p == .po then chain else fun _ _ => false

private def ignoreRef : Unit → Matrix 3 := fun _ _ _ => false
private def po : SimpleExpr Unit := .prim .po
private def full : Env 3 := { guardedChain with active := fun _ => true }

-- Raw universe, complement and optional identity include inactive events.
example : ((SimpleExpr.identity (.base .u)).eval guardedChain ignoreRef) 1 1 = true := by decide
example : ((SimpleExpr.identity (.compl (.base .r))).eval guardedChain ignoreRef) 1 1 = true := by
  decide
example : (po.optional.eval guardedChain ignoreRef) 1 1 = true := by decide
example : ((Expr.simple po.optional).eval guardedChain ignoreRef) 1 1 = false := by decide

-- A composition pivot and all closure vertices must be active.
example : ((po.seq po).eval guardedChain ignoreRef) 0 2 = false := by decide
example : ((Expr.plus po).eval guardedChain ignoreRef) 0 2 = false := by decide
example : ((Expr.plus po).eval full ignoreRef) 0 2 = true := by decide
example : ((Expr.plus po).eval full ignoreRef) 0 0 = false := by decide
example : ((Expr.star po).eval guardedChain ignoreRef) 0 0 = true := by decide
example : ((Expr.star po).eval guardedChain ignoreRef) 1 1 = false := by decide

private def twoCycle : Matrix 2 := fun a b => a != b
example : CheckKind.irreflexive.test twoCycle = true := by decide
example : CheckKind.acyclic.test twoCycle = false := by decide
example : twoCycle.plus 0 0 = true := by decide

private def emptyEnv : Env 0 := ⟨Fin.elim0, Fin.elim0, fun _ => Fin.elim0, fun _ => Fin.elim0⟩
private def malformed : Program :=
  ⟨[⟨.hb, .simple (.ref (.ordinary "missing"))⟩], [], [], []⟩

-- Names are resolved before looking at entries, even for a zero-event model.
example : (match malformed.run emptyEnv with
    | .error (.unknownName (.ordinary "missing")) => true
    | _ => false) = true := by decide

private def rawRf : Env 3 := { full with rel := fun _ => chain }
-- Binding bounds still apply to an abstract raw primitive (neither end here is W or R).
example : ((SimpleExpr.prim .rf).eval rawRf ignoreRef) 0 1 = true := by decide
example : ((Expr.simple (.prim .rf)).evalBinding rawRf ignoreRef) 0 1 = false := by decide

private def conflict : Env 2 where
  active _ := true
  visible _ := true
  set s a := s == .w && a == 0 || s == .r && a == 1
  rel p a b := (p == .loc || p == .ext) && a != b

private def checkRC11 (η : Env 2) : Option (Bool × Bool × Bool × List (String × List (Fin 2 × Fin 2))) :=
  match RC11.program.run η with
  | .error _ => none
  | .ok report => some (report.consistent, report.raceFree, report.hb 0 1, report.ub)

#guard checkRC11 conflict == some (true, false, false, [("race", [(0, 1), (1, 0)])])
#guard checkRC11 { conflict with visible := (· == 0) } ==
    some (true, true, false, [("race", [])])
#guard checkRC11 { conflict with rel := fun p a b =>
    (p == .po && a == 0 && b == 1) || conflict.rel p a b } ==
    some (true, true, true, [("race", [])])
-- A failed consistency test must not erase independently computed UB witnesses.
#guard checkRC11 { conflict with rel := fun p a b =>
    (p == .co && a == 0 && b == 0) || conflict.rel p a b } ==
    some (false, false, false, [("race", [(0, 1), (1, 0)])])

end Silmaril.Cerberus.Bmc.Cat.Tests

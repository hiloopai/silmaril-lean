module

import Silmaril.Calculi.ForspLisp.Composition
meta import Silmaril.Calculi.ForspMeta.Program
meta import Silmaril.Calculi.ForspLisp.Demo

/-! # Regressions through the Forsp source reader and the core machine -/

namespace Silmaril.Calculi.ForspLisp.Checks
open Profiles

private def yields (p : Profile) (n : Nat) (text : String) (s : State) : Bool :=
  (evalText p n text).toOption == some s

private def number (n : Int) : State := .done (.datum (.num n))

-- Lexical capture, primitive shadowing, higher-order calls, and delayed branches.
#guard yields lists 30 Demo.capture (number 7)
#guard yields extended 30 "((lambda (+) (+ 8)) (lambda (x) x))" (number 8)
#guard yields extended 30 "((lambda (op) (op 15 7)) -)" (number 8)
#guard yields lists 30 "(if () missing 42)" (number 42)
#guard yields lists 30 "(if 0 41 (if))" (number 41)
#guard yields lists 30 "(if (lambda (x) x) 40 missing)" (number 40)
#guard yields lists 30 "((lambda (x) (lambda (y) x)) 9)"
  (.done (.closure ⟨none, "y", .sym "x"⟩ [("x", .datum (.num 9))]))

-- A quotation is data, even when its payload has malformed program syntax.
#guard yields lists 2 "'(if)" (.done (.datum (.list [.sym "if"])))
#guard yields lists 2 "''x" (.done (.datum (.list [.sym "quote", .sym "x"])))
#guard yields lists 2 "+18446744073709551616" (number 18446744073709551616)
#guard yields lists 30 "(list)" (.done (.datum (.list [])))
#guard yields lists 30 "(car (cdr (list 'first -8 'last)))" (number (-8))

private def copied : State :=
  .done (.datum (.list [.sym "a", .list [.sym "b", .num 2], .sym "c"]))

#guard yields lists 105 Demo.copy copied
#guard yields extended 105 Demo.copy copied
#guard yields lists 206 Demo.factorial (.error (.unbound "="))
#guard yields extended 205 Demo.factorial (.ret (.datum (.num 120)) .halt)
#guard yields extended 206 Demo.factorial (number 120)

-- Errors retain the guest name/message. Operator evaluation precedes all
-- operands, which precede the callable and arity checks.
#guard yields lists 20 "(bad first second)" (.error (.unbound "bad"))
#guard yields lists 20 "(list first second)" (.error (.unbound "first"))
#guard yields lists 20 "(1 missing)" (.error (.unbound "missing"))
#guard yields lists 20 "(1 2)" (.error .notCallable)
#guard yields lists 20 "((lambda (x) x))" (.error .arity)
#guard yields lists 20 "((lambda (x) x) 1 2)" (.error .arity)
#guard yields lists 20 "(list (lambda (x) x))" (.error .expectedData)
#guard yields lists 20 "(car ())" (.error (.primitive "car" "expected a nonempty list"))
#guard ["(quote)", "(quote a b)", "(lambda x 1)", "(if 1 2)", "(rec f (a b) a)"].all
  fun text => yields lists 1 text (.error .badForm)
#guard ["", "1 2", "'", "(')", "(x", "x)"].all fun text => (read text).toOption.isNone

-- Exhausting host fuel gives no observation. Guest exhaustion returns the
-- full pending state. Feed that result directly to the same loop.
#guard (Host.observe (Forsp.run Host.rules (Host.handler lists) 0 (Host.start 4 (.num 1)))).isNone
#guard yields lists 0 "7" (.start (.num 7))
#guard yields lists 1 "7" (.ret (.datum (.num 7)) .halt)

private def resumes : Bool :=
  match evalText extended 100 Demo.factorial with
  | .ok s =>
    !s.terminal && Host.observe (Forsp.run Host.rules (Host.handler extended)
      (Host.budget 106) (Host.resume 106 s)) == some (number 120)
  | _ => false

#guard resumes

private def prefixes (text : String) : Bool :=
  match read text with
  | .ok e => (List.range 32).all fun n => interpret extended n e == some (run extended n (.start e))
  | _ => false

#guard [Demo.spin, Demo.capture, "(- 9 2)", "(if (car ()) 1 2)"].all prefixes

-- The outer program is the generic Forsp self-interpreter.
#guard (ForspMeta.interpret Host.rules (Host.handler extended) (Host.budget 11)
  (Host.start 11 (.list [.sym "+", .num 19, .num 23]))).bind Host.observe == some (number 42)

end Silmaril.Calculi.ForspLisp.Checks

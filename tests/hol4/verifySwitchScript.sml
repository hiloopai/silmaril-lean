open HolKernel Parse boolLib bossLib switchTheory probeTheory CheckedGoals
val _ = new_theory "verifySwitch"

val _ = matches
  ``(!x (f:'a -> 'r) g. switch$state_CASE (switch$Cold x) f g = f x) /\
    (!x (f:'a -> 'r) g. switch$state_CASE (switch$Warm x) f g = g x)`` state_case_def
val _ = matches
  ``!t:'a switch$state. switch$hot t = case t of switch$Warm _ => T | _ => F`` hot_def
val _ = matches
  ``!t:'a switch$state. switch$read t = case t of switch$Warm x => x | switch$Cold y => y`` read_def

(* Read the statements. Lem leaves the two lemma proofs open. *)
val expected = [
  ``switch$read (switch$Warm T)``, ``switch$read (switch$Cold T)``,
  ``!x:'a. switch$hot (switch$Warm x)``, ``~(!x:'a. switch$hot (switch$Cold x))``]
val goals = TextIO.openIn "statements"
fun readGoal () =
  case TextIO.inputLine goals of
    SOME s => Parse.Term [QUOTE s]
  | NONE => raise Fail "missing statement"
fun verify want =
  let val raw = readGoal ()
      val th = prove ((if is_neg want then mk_neg raw else raw), simp [read_def, hot_def])
  in matches want th end
val _ = List.app verify expected
val _ = if TextIO.endOfStream goals then TextIO.closeIn goals else raise Fail "extra statement"

val _ = export_theory()

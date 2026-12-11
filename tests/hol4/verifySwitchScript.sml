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
val _ = statements "probe.statements" (simp [read_def, hot_def]) [
  (true,  ``switch$read (switch$Warm T)``),
  (true,  ``switch$read (switch$Cold T)``),
  (true,  ``!x:'a. switch$hot (switch$Warm x)``),
  (false, ``~(!x:'a. switch$hot (switch$Cold x))``)]

val _ = export_theory()

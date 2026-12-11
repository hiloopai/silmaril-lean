(* Save the checked kernel proposition, including the unused type variable. *)
val proveWordLemma = word_lemma
fun word_lemma (name, tm, tac) = let
  val th = proveWordLemma (name, tm, tac)
  val goal = proposition th
  val xs = ["hol", "claim", current_theory (), name] @ typ (type_of goal) @ expr [] goal
  val _ = TextIO.output (out, row xs)
  val _ = TextIO.flushOut out
in th end

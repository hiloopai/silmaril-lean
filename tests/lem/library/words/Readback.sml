(* Save each original kernel proposition, including the unused type variable. *)
fun readWord name th = let
  val goal = proposition th
  val xs = ["hol", "claim", current_theory (), name] @ typ (type_of goal) @ expr [] goal
in TextIO.output (out, row xs); TextIO.flushOut out end

val proveWordAssertion = lem_assertion
fun lem_assertion name tm = (
  proveWordAssertion name tm;
  readWord name (DB.fetch (current_theory ()) name))

val proveWordLemma = word_lemma
fun word_lemma (name, tm, tac) = let
  val th = proveWordLemma (name, tm, tac)
  val _ = readWord name th
in th end

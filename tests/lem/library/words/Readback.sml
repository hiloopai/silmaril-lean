(* Save each original kernel proposition, including the unused type variable. *)
fun width a = case dest_thy_type a of
    {Thy="fcp", Tyop="bit0", Args=[x]} => 2 * width x
  | {Thy="fcp", Tyop="bit1", Args=[x]} => 2 * width x + 1
  | _ => wordBits a

fun wordType a =
  if is_vartype a then ["typevar", dest_vartype a]
  else case dest_thy_type a of
    {Thy="fcp", Tyop="cart", Args=[b,n]} =>
      if b = bool then ["word" ^ Int.toString (width n)] else typ a
  | {Thy="bool", Tyop="itself", Args=[n]} => ["itself" ^ Int.toString (width n)]
  | {Thy="lem_word", Tyop="bitSequence", Args=[]} => ["bitSequence"]
  | {Thy="option", Tyop="option", Args=[x]} => "option" :: wordType x
  | {Thy="min", Tyop="fun", Args=[x,y]} => "arr" :: wordType x @ wordType y
  | _ => typ a

fun readWord name th = let
  val goal = proposition th
  val xs = ["hol", "claim", current_theory (), name] @ wordType (type_of goal) @ exprWith wordType [] goal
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

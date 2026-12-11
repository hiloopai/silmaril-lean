(* Extend the existing kernel reader at the nominal sequence and word types. *)
fun width (Type ("Numeral_Type.bit0", [a])) = 2 * width a
  | width (Type ("Numeral_Type.bit1", [a])) = 2 * width a + 1
  | width a = Readback.wordBits a

fun wordType (Type ("Word.word", [a])) = ["word" ^ string_of_int (width a)]
  | wordType (Type ("itself", [a])) = ["itself" ^ string_of_int (width a)]
  | wordType (Type ("Lem_word.bitSequence", [])) = ["bitSequence"]
  | wordType (Type ("Option.option", [a])) = "option" :: wordType a
  | wordType (Type ("fun", [a, b])) = "arr" :: wordType a @ wordType b
  | wordType (TVar ((name, i), [s])) = ["typevar", name, string_of_int i, s]
  | wordType a = Readback.typ a

fun wordClaim th =
  let
    val name = Thm_Name.print (Thm.get_name_hint th)
    val body = Readback.proposition th
  in
    ["isabelle", "claim"] @ Readback.qualified name @
      wordType (fastype_of body) @ Readback.exprWith wordType body
  end

val _ = Readback.write (map wordClaim proofs)

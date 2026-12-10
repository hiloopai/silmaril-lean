module

import Silmaril.Logic.Lem.Library.Numbers.Sites.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs

/-! # Distinguish exact numerical printer sites from foreign text and missing operations -/

namespace Silmaril.Logic.Lem.Library.Numbers.Sites.Tests
open Core Elaboration

private def run (p : Profile) (sources : Sources) : Check (List Bool) :=
  let C := (catalogue p .unit).withFloatHeads
  let data := C.adapter.combine (Library.Adapter.adapter p.target (FixedTypes.extend .unit)) rfl
  let hooks := ((Sites.adapter C (types .unit)).combine data rfl).hooks
  (linkSourcesWith _ (types .unit) hooks sources).map fun b => b.development.claims.map Claim.run

private def words := "
type int32
type int64
type float32
declare hol target_rep type int32 = `word32`
declare isabelle target_rep type int32 = `word` 32
declare hol target_rep type float32 = `XXX`
declare isabelle target_rep type float32 = `???`
val int32Div : int32 -> int32 -> int32
declare hol target_rep function int32Div i1 i2 = ((`word_div` i1 i2) : int32)
declare isabelle target_rep function int32Div = infix `div`"

private def hol := Profile.hol id id
private def rejects (p : Profile) (s : String) :=
  (Surface.parseFileNamed "num.lem" s).isOk && !(run p [("num.lem", s)]).isOk

#guard (run hol [("num.lem", words)]).isOk
#guard (run .isabelle [("num.lem", words)]).isOk
#guard rejects hol (words.replace "word_div" "word_quot")
#guard rejects hol (words.replace "i1 i2)" "i2 i1)")
#guard rejects hol (words.replace "i1 i2)" "i1 i1)")
#guard rejects hol (words.replace ": int32)" ": int64)")
#guard rejects hol (words.replace "`word32`" "`word64`")
#guard rejects hol (words ++ "\ndeclare hol target_rep type int32 = `word32`")
#guard rejects .isabelle (words.replace "`word` 32" "`word` 64")
#guard rejects .isabelle (words.replace "`div`" "`mod`")
#guard rejects .isabelle "val natMin : nat -> nat -> nat declare isabelle target_rep function natMin = `min`"

-- The text PRE is an obligation. It cannot change an ordinary body,
-- even if that body disagrees with the intended predecessor.
#guard (run hol [
  ("string.lem", "val stringLength : string -> nat"),
  ("num.lem", "open import String val natLess : nat -> nat -> bool
    val natPred : nat -> nat let natPred x = x
    declare hol target_rep function natPred = `PRE`
    assert unchanged : natLess (natPred (stringLength \"a\")) (stringLength \"a\")")
]).toOption == some [false]

private def typesFile := ("num.lem", "type natural type integer")
private def unavailableSource := "
open import Num
val naturalOfString : string -> natural
declare compile_message naturalOfString = \"no Isabelle mapping\"
val integerRem_t : integer -> integer -> integer"

#guard (run .isabelle [typesFile, ("num_extra.lem", unavailableSource)]).isOk
#guard !(run .isabelle [typesFile, ("num_extra.lem", unavailableSource),
  ("use.lem", "open import Num_extra let f x = naturalOfString x")]).isOk
#guard !(run .isabelle [typesFile, ("num_extra.lem", unavailableSource.replace "-> natural" "-> nat")]).isOk
#guard !(run .isabelle [typesFile, ("num_extra.lem", unavailableSource.replace
  "val naturalOfString : string -> natural" "")]).isOk
#guard !(run .isabelle [typesFile, ("num_extra.lem",
  unavailableSource ++ " val integerRem_t : integer -> integer -> integer")]).isOk

end Silmaril.Logic.Lem.Library.Numbers.Sites.Tests

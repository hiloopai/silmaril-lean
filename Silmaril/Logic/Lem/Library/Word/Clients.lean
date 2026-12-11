module

public import Silmaril.Logic.Lem.Library.Word.Correspondence
public import Silmaril.Logic.Lem.Library.Word.SizeLink
meta import Silmaril.Logic.Lem.Library.Word.SizeLink
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Defs
meta import Silmaril.Logic.Lem.Library.Word.Link
meta import Silmaril.Logic.Lem.Classes.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Parsed word clients in a composed policy with real numeral dictionaries -/

namespace Silmaril.Logic.Lem.Library.Word.Clients
open Core Elaboration

@[expose] public def hol : Backend := .hol ⟨fun _ _ => 0⟩
@[expose] public def byte := fixed 8 (by decide)

@[expose] public def numProfile : Backend → Numbers.Profile
  | .hol _ => .hol id id
  | .isabelle => .isabelle

@[expose] public def policy (P : Profile) (b : Backend) :=
  let base := Numbers.FixedTypes.extend (P.extend .unit)
  let words := (rules b P .unit).union (Numbers.rules (numProfile b) (P.extend .unit)) (by cases b <;> rfl)
  let libs := (Classes.Adapter.rules b.target).union (Library.Adapter.rules b.target base) rfl
  (words.union libs rfl).union (Pattern.Linker.rules b.target (P.types .unit)) rfl

/-- Use a shared positive width interpretation for the whole development. -/
@[expose] public def link (P : Profile) (b : Backend) (fs : List Surface.File) :
    Check (DevelopmentWith (policy P b) (P.types .unit) fs) :=
  let D := P.types .unit
  let base := Numbers.FixedTypes.extend (P.extend .unit)
  let t := b.target
  let libs := (Classes.Adapter.adapter t D).combine (Library.Adapter.adapter t base) rfl
  let nums := numProfile b
  have same : b.target = nums.target := by cases b <;> rfl
  let wordRules := (rules b P .unit).union (Numbers.rules nums (P.extend .unit)) same
  let words := (adapter b P .unit).combine (Numbers.adapter nums (P.extend .unit)) same
  let a := words.combine libs rfl
  let c := Component.left (D := D) (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t base) rfl
  let l := Component.right (D := D) (a := Classes.Adapter.rules t) (b := Library.Adapter.rules t base) rfl
  let both := Component.right (D := D) (a := wordRules)
    (b := (Classes.Adapter.rules t).union (Library.Adapter.rules t base) rfl) rfl
  let ws := (Component.left (D := D) (a := rules b P .unit)
    (b := Numbers.rules nums (P.extend .unit)) same).trans (Component.left (a := wordRules)
      (b := (Classes.Adapter.rules t).union (Library.Adapter.rules t base) rfl) rfl)
  let family : Elaboration.Adapter _ D := fun r i =>
    let cls := (c.trans both).trans i
    let num := Classes.Adapter.numerals cls ((l.trans both).trans i) rfl
    (sizeHooks (ws.trans i) cls).orElse (num.orElse (a r i))
  let hooks := (family.combine (Pattern.Linker.adapter t D) rfl).hooks
  linkFilesWith _ D hooks fs

@[expose] public def run (b : Backend) (fs : List Surface.File) : Check (List Bool) :=
  (link byte b fs).map fun dev => dev.claims.map Claim.run

@[expose] public def num := "
type integer type natural
class inline (Numeral 'a) val fromNumeral : numeral -> 'a end
val integerFromNumeral : numeral -> integer
instance (Numeral integer) let fromNumeral n = integerFromNumeral n end
val natFromNumeral : numeral -> nat
instance (Numeral nat) let fromNumeral n = natFromNumeral n end"

@[expose] public def client := "
open import Machine_word Num
let x : mword ty8 = proverWordFromInteger 255
let y : mword ty8 = proverWordFromInteger 1
let sliced : mword ty8 = word_extract 1 2 x
assert negative : signedLess x y
assert unsigned : unsignedLess x y
assert wrapped : unsignedLess (plus x y) y
assert widened : getBit sliced 3"

private def machine := "
open import Num
type mword 'a
declare hol target_rep type mword 'a = `words$word` 'a
declare isabelle target_sorts mword = `len`
type ty8
declare isabelle target_rep type ty8 = `8`
val proverWordFromInteger : forall 'a. integer -> mword 'a
val plus : forall 'a. mword 'a -> mword 'a -> mword 'a
val signedLess : forall 'a. mword 'a -> mword 'a -> bool
val unsignedLess : forall 'a. mword 'a -> mword 'a -> bool
val word_extract : forall 'a 'b. nat -> nat -> mword 'a -> mword 'b
declare hol target_rep function word_extract lo hi v = `words$word_extract` hi lo v
declare isabelle target_rep function word_extract lo hi v = `Word.slice` lo v
val getBit : forall 'a. mword 'a -> nat -> bool"

private def exampleFile (b : Backend) (src := machine) :=
  (parseSources [("num.lem", num), ("machine_word.lem", src), ("client.lem", client)]).bind (run b)

#guard (exampleFile hol).toOption == some [true, false, true, false]
#guard (exampleFile .isabelle).toOption == some [true, false, true, true]

private def rejects (b : Backend) (before after : String) : Bool :=
  let s := machine.replace before after
  s != machine && (Surface.parseFileNamed "machine_word.lem" s).isOk && !(exampleFile b s).isOk

#guard rejects hol "` hi lo v" "` lo hi v"
#guard rejects .isabelle "`Word.slice` lo" "`Word.slice` hi"
#guard rejects hol "`words$word`" "`words$other`"
#guard rejects .isabelle "ty8 = `8`" "ty8 = `7`"
#guard rejects hol "type ty8" "type ty0"
#guard rejects hol "nat -> nat -> mword 'a -> mword 'b" "nat -> nat -> mword 'b -> mword 'a"
#guard rejects hol "val plus" "val plus : forall 'a. mword 'a -> mword 'a -> mword 'a val plus"
#guard (find? .hol ["Word", "plus"]).isNone
#guard (find? .isabelle ["Machine_word", "wordToHex"]).isNone
#guard (symbols.map Symbol.key).eraseDups.length == 50
#guard Symbol.hex 0 == [48] && Symbol.hex 175 == [65, 70]

end Silmaril.Logic.Lem.Library.Word.Clients

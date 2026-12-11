module

public import Silmaril.Logic.Lem.Library.Word.Dimension
public import Silmaril.Logic.Lem.Library.Word.Clients
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # Three nominal widths in one parsed Machine_word development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed
open Core Elaboration Shallow

set_option maxRecDepth 60000

/-- The first two sources use release declarations with a narrowed import list.
Each block between blank lines is checked verbatim in the release replay. -/
def client := lem_files% [
  "num.lem" => "class inline ( Numeral 'a )\x20
  val fromNumeral : numeral -> 'a\x20
end

val natFromNumeral : numeral -> nat

instance (Numeral nat)
  let fromNumeral n = natFromNumeral n
end",
  "machine_word.lem" => "open import Num

type mword 'a
declare isabelle target_sorts mword = `len`

class (Size 'a)
  val size : nat
end

declare isabelle target_rep type mword 'a = `Word.word` 'a
declare hol      target_rep type mword 'a = `words$word` 'a

type ty7
type ty8

type ty16

instance (Size ty7) let size = 7 end
instance (Size ty8) let size = 8 end

instance (Size ty16) let size = 16 end

declare isabelle target_rep type ty7 = `7`
declare isabelle target_rep type ty8 = `8`

declare isabelle target_rep type ty16 = `16`

declare hol target_rep type ty7 = `7`
declare hol target_rep type ty8 = `8`

declare hol target_rep type ty16 = `16`

val zeroExtend : forall 'a 'b. Size 'b => mword 'a -> mword 'b

declare isabelle target_rep function zeroExtend = `Word.ucast`
declare hol      target_rep function zeroExtend = `words$w2w`

val signExtend : forall 'a 'b. Size 'b => mword 'a -> mword 'b

declare isabelle target_rep function signExtend = `Word.scast`
declare hol      target_rep function signExtend = `words$sw2sw`",
  "client.lem" => "open import Machine_word
val signed : mword ty8 -> mword ty16
let signed x = signExtend x
val unsigned : mword ty8 -> mword ty16
let unsigned x = zeroExtend x
val signedShort : mword ty8 -> mword ty7
let signedShort x = signExtend x
val unsignedShort : mword ty8 -> mword ty7
let unsignedShort x = zeroExtend x"]

def dest (wide : Bool) : Nat := if wide then 16 else 7

abbrev scheme (wide : Bool) : Scheme :=
  ⟨0, (mword (indexTy "ty8")).arr (mword (indexTy (if wide then "ty16" else "ty7")))⟩

abbrev Cast (wide : Bool) := BitVec (dimindex.width (index 8)) → BitVec (dimindex.width (index (dest wide)))
abbrev Dev (b : Backend) := DevelopmentWith (Clients.policy dimindex b) (dimindex.types .unit) client.val

def name (wide sign : Bool) : String :=
  (if sign then "signed" else "unsigned") ++ if wide then "" else "Short"

noncomputable def operation (wide sign : Bool) : Cast wide :=
  if sign then BitVec.signExtend _ else BitVec.setWidth _

/-- Resolve the definition in the final world. The carrier cast is
reflexive at each destination since lookup computes on the literal names. -/
noncomputable def value (b : Backend) (wide : Bool) (k : String) : Option (Cast wide) :=
  (Clients.link dimindex b client.val).toOption.bind fun d =>
    (Shallow.value? d ["Client", k] (scheme wide)).map fun f => cast (by cases wide <;> rfl) (f.apply Fin.elim0)

/-- Observe the same resolved symbol in the sorted HOL family and
the Isabelle/HOL table, using the source's full input and output type. -/
def Targets {b} (d : Dev b) (wide sign : Bool)
    (x : Shallow.Value d ["Client", name wide sign] (scheme wide)) : Prop :=
  letI := dimindex.types .unit
  let M := d.world.runtimeAt d.files.extension.types_eq
  let r : Ref d.world.frag 0 := ⟨scheme wide, x.symbol, Ty.param⟩
  (∀ V, HEq (HOL4.FromLem.Family.read V (.global r) (name wide sign) M Fin.elim0) (operation wide sign)) ∧
    HEq ((ToIsabelle.nativeEquiv (dimindex.types .unit) Fin.elim0 _).symm
      (ToIsabelle.value (ToIsabelle.encodeTable M) (.global r) Fin.elim0)) (operation wide sign)

end Silmaril.Logic.Lem.Library.Word.Mixed

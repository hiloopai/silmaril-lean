module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Examples
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import all Silmaril.Logic.Lem.Recursion.NatMatch.Examples
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Original String.makeString over List.replicate on both prover selections

Source from Lem 3802cb0, library/string.lem lines 59–63 and 73–78.
See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Make
open Core Shallow Recursion.NatMatch.Examples
set_option maxRecDepth 40000

def files := lem_files% ["string.lem" => "open import List
val toString : list char -> string
declare ocaml    target_rep function toString = `Xstring.implode`
declare hol      target_rep function toString = `IMPLODE`
declare isabelle target_rep function toString s = ``s
declare coq      target_rep function toString = `string_from_char_list` (* TODO: check *)

val makeString : nat -> char -> string
let makeString len c = toString (replicate len c)
declare ocaml    target_rep function makeString = `String.make`
declare isabelle target_rep function makeString = `List.replicate`
declare hol      target_rep function makeString = `REPLICATE`
declare coq      target_rep function makeString = `string_make_string`"]

variable (isa : Bool)

/-- Continue the checked List import in its original Standard world. -/
def linked := files.resume (Replicate.project isa) (by cases isa <;> lem_rfl)

theorem linked_ok : Standard.linkAfter (Replicate.project isa) _ = .ok (linked isa) :=
  files.resume_ok _ _

/-- The observation specification. The linker uses the live Lem body. -/
def spec (base : TypeModel) : Numbers.Op (Scalar.types base) :=
  ⟨"String", "makeString", .arr .nat (.arr Scalar.char Scalar.string), @List.replicate UInt8⟩

def symbol := (value? (linked isa).development ["String", "makeString"] (spec .unit).scheme).get
  (by cases isa <;> lem_rfl)

theorem types_eq : (linked isa).development.world.types = Scalar.types (linked isa).prepared.types :=
  (linked isa).development.files.extension.types_eq.trans (linked isa).prepared.scalars.eq_types.symm

attribute [local irreducible] linked symbol
def makeString : Nat → UInt8 → List UInt8 :=
  cast (congrArg (fun T => @Val _ T Fin.elim0 (spec .unit).ty) (types_eq isa))
    ((linked isa).development.world.runtime (spec .unit).scheme (symbol isa).symbol Fin.elim0)

end Silmaril.Logic.Lem.Library.Strings.Make

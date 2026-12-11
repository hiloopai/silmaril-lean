module

public import Silmaril.Logic.Lem.Library.Lists.Index.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import all Silmaril.Logic.Lem.Library.Lists.Index.Continuation
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # String_extra.nth over the original List.index and List_extra.nth

Source from Lem 3802cb0, library/string.lem lines 50–54 and
string_extra.lem lines 113–117. See NOTICES/Lem/LICENSE. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Offset
open Core Shallow Elaboration Recursion.Spine Lists
set_option maxRecDepth 60000

def files := lem_files% [
  "string.lem" => "val toCharList : string -> list char
declare ocaml    target_rep function toCharList = `Xstring.explode`
declare hol      target_rep function toCharList = `EXPLODE`
declare isabelle target_rep function toCharList s = ``s
declare coq      target_rep function toCharList = `string_to_char_list` (* TODO: check *)",
  "string_extra.lem" => "open import String
open import List_extra
val nth : string -> nat -> char
let nth s n = List_extra.nth (toCharList s) n

declare hol      target_rep function nth l n = `SUB` (l, n)
declare ocaml    target_rep function nth     = `String.get`"]

/-- Observation contract for the chosen pointed byte carrier. The source body stays live. -/
def spec (base : TypeModel) : Numbers.Op (Scalar.types base) :=
  ⟨"String_extra", "nth", .arr Scalar.string (.arr .nat Scalar.char), Extra.nth (0 : UInt8)⟩

abbrev byte : TyEnv 1 := fun _ => ⟨UInt8, 0⟩

noncomputable section
attribute [local irreducible] Index.project Index.origin Index.linked

variable (isa : Bool) (b : Index.IndexBody isa)

/-- Check the two new files after the polymorphic List and List_extra imports.
The index body is a parameter so the prior compilation need not run again. -/
def continueFile :=
  buildWith (Extra.Literal.target isa) (Index.linked isa b).val.exports (Index.finalWorld isa b)
    ((Index.hooks isa).forward (Index.finalExtension isa b)) files.val.length files.val

def checked := Shallow.success (continueFile isa b) (by cases isa <;> lem_rfl)

def symbol := (value? (checked isa b).val ["String_extra", "nth"] (spec .unit).scheme).get
  (by cases isa <;> lem_rfl)

theorem types_eq : (checked isa b).val.world.types = Scalar.types (Index.types isa) :=
  (checked isa b).val.files.extension.types_eq.trans ((Index.finalTypes isa b).trans
    (Index.project isa).prepared.scalars.eq_types.symm)

attribute [local irreducible] checked symbol
/-- Read the checked symbol at the byte carrier. -/
def nth : List UInt8 → Nat → UInt8 :=
  cast (congrArg (fun T => @Val _ T Fin.elim0 (spec .unit).ty) (types_eq isa b))
    ((checked isa b).val.world.runtime (spec .unit).scheme (symbol isa b).symbol Fin.elim0)

end
end Silmaril.Logic.Lem.Library.Strings.Offset

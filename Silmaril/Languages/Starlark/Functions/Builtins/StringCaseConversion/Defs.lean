module

public import Init.Data.String.Iterate
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Unicode.Tables

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def applyCaseDelta (mapping : SimpleCaseMapping) (c : Char) (deltas : SimpleCaseDeltas) : Char :=
  Char.ofNat (((c.toNat : Int) + deltas.forMapping mapping).toNat)

def mapSimpleCase (mapping : SimpleCaseMapping) (c : Char) : Char :=
  match unicodeSimpleCaseRanges.lookup c.toNat with
  | none => c
  | some deltas => applyCaseDelta mapping c deltas

/-- The flag chooses lower for the next scalar in capitalize and title.
Title advances it from the emitted scalar. -/
def caseConversionStep (kind : StringCaseConversion) (lowerNext : Bool) (c : Char) : Bool × Char :=
  match kind with
  | .lower => (false, mapSimpleCase .lower c)
  | .upper => (false, mapSimpleCase .upper c)
  | .capitalize => (true, mapSimpleCase (if lowerNext then .lower else .title) c)
  | .title =>
    let emitted := mapSimpleCase (if lowerNext then .lower else .title) c
    (caseMaskIsCased (caseScalarMask emitted), emitted)

def caseConversionFoldStep {α : Type} (kind : StringCaseConversion) (add : α → Char → α)
    (acc : Bool × α) (c : Char) : Bool × α :=
  let (next, emitted) := caseConversionStep kind acc.1 c
  (next, add acc.2 emitted)

def caseConversionByteSize (kind : StringCaseConversion) (text : String) : Nat :=
  (text.foldl (caseConversionFoldStep kind (fun n c => n + c.utf8Size)) (false, 0)).2

/-- Both passes traverse UTF-8 scalars. The first pass computes the exact
output width without building a string or list of mapped scalars. -/
def stringCaseConversionQuery (kind : StringCaseConversion) (text : String) : Except Error Lists.Value := do
  checkSequenceSize (caseConversionByteSize kind text)
  let reversed := (text.foldl (caseConversionFoldStep kind (fun cs c => c :: cs)) (false, [])).2
  return .string (String.ofList reversed.reverse)

def stringCaseConversionAt (kind : StringCaseConversion) (text : String) : Meaning Lists.Value :=
  fromExcept (stringCaseConversionQuery kind text)

end Silmaril.Languages.Starlark.Functions.Builtins

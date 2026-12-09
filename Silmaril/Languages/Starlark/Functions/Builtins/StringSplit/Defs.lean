module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Scan in one direction. A spent budget preserves the remainder after the
leading delimiter run, including spaces after its first nonspace character. -/
def collectSpaceFields (budget : Option Nat) (current : List Char)
    (seen : List (List Char)) : List Char → List (List Char)
  | [] => if current.isEmpty then seen.reverse else (current.reverse :: seen).reverse
  | c :: rest =>
    if IsSplitSpace c then
      if current.isEmpty then collectSpaceFields budget [] seen rest
      else if budget = some 0 then ((current.reverse ++ c :: rest) :: seen).reverse
      else collectSpaceFields (budget.map (· - 1)) [] (current.reverse :: seen) rest
    else collectSpaceFields budget (c :: current) seen rest

def whitespaceSplitFields (kind : StringSplit) (text : String) (count : Int) : List (List Char) :=
  match kind with
  | .left => collectSpaceFields (replacementBudget count) [] [] text.toList
  | .right => (collectSpaceFields (replacementBudget count) [] [] text.toList.reverse).reverse.map List.reverse

/-- Pinned Go splits explicitly separated strings from the left even for
rsplit. A bounded rsplit retains a suffix of the forward, nonoverlapping cuts. -/
def retainSplitSites (kind : StringSplit) (count : Int) (sites : List Nat) : List Nat :=
  match kind with
  | .left => sites
  | .right => match replacementBudget count with
    | none => sites
    | some limit => sites.drop (sites.length - limit)

def explicitSplitSites (kind : StringSplit) (text sep : String) (count : Int) : List Nat :=
  retainSplitSites kind count (replacementSites text sep (if kind = .left then count else -1))

def sliceSplitFields (source : ByteArray) (width cursor : Nat) (seen : List ByteArray) :
    List Nat → List ByteArray
  | [] => (source.extract cursor source.size :: seen).reverse
  | offset :: rest =>
    sliceSplitFields source width (offset + width) (source.extract cursor offset :: seen) rest

def checkedSplitCount : Option Lists.Value → Except Error Int
  | none => .ok (-1)
  | some value => checkedNativeMethodInt Error.stringSplitCountType Error.stringSplitCountOverflow value

def checkedSplitSeparator : Option Lists.Value → Except Error (Option String)
  | none | some (.scalar .none) => .ok none
  | some (.string text) => if text = "" then .error .emptySplitSeparator else .ok (some text)
  | some value => .error (.stringSplitSeparatorType value)

/-- At this value the pinned reverse whitespace path overflows maxsplit+1
before it can produce fields. Checked planning otherwise allocates by reached fields. -/
def splitCapacityOverflows (kind : StringSplit) (sep : Option String) (count : Int) : Prop :=
  kind = .right ∧ sep = none ∧ count = 9223372036854775807

instance (kind : StringSplit) (sep : Option String) (count : Int) :
    Decidable (splitCapacityOverflows kind sep count) := by
  unfold splitCapacityOverflows
  infer_instance

def checkedSplitFields (kind : StringSplit) (text : String) (sep : Option String) (count : Int) :
    Except Error (List Lists.Value) := do
  if splitCapacityOverflows kind sep count then throw .splitWhitespaceCapacityOverflow
  match sep with
  | none =>
    let fields := whitespaceSplitFields kind text count
    checkSequenceSize fields.length
    return fields.map fun field => .string (String.ofList field)
  | some separator =>
    let sites := explicitSplitSites kind text separator count
    checkSequenceSize (sites.length + 1)
    let fields := sliceSplitFields text.toUTF8 separator.toUTF8.size 0 [] sites
    fields.mapM fun bytes => decodeString bytes .invalidSplitUTF8

def stringSplitQuery (kind : StringSplit) (text : String) (sep maxsplit : Option Lists.Value) :
    Except Error (List Lists.Value) := do
  let count ← checkedSplitCount maxsplit
  let separator ← checkedSplitSeparator sep
  checkedSplitFields kind text separator count

def stringSplitAt (kind : StringSplit) (text : String) (sep maxsplit : Option Lists.Value) :
    Meaning Lists.Value :=
  fromExcept (stringSplitQuery kind text sep maxsplit) >>= allocate

end Silmaril.Languages.Starlark.Functions.Builtins

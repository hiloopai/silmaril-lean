module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Visit byte candidates left to right, advancing beyond each selected occurrence. -/
def collectReplacementSites (source old : ByteArray) (nonempty : 0 < old.size)
    (budget : Option Nat) (offset : Nat) (seen : List Nat) : List Nat :=
  if budget = some 0 then seen.reverse
  else if offset + old.size ≤ source.size then
    if byteMatchesAt source old offset then
      collectReplacementSites source old nonempty (budget.map (· - 1)) (offset + old.size) (offset :: seen)
    else collectReplacementSites source old nonempty budget (offset + 1) seen
  else seen.reverse
termination_by source.size + 1 - offset

/-- The empty needle visits the beginning and then one boundary per scalar. -/
def collectInsertionSites : List Char → Option Nat → Nat → List Nat → List Nat
  | chars, budget, offset, seen =>
    if budget = some 0 then seen.reverse
    else
      match chars with
      | [] => (offset :: seen).reverse
      | c :: rest => collectInsertionSites rest (budget.map (· - 1)) (offset + c.utf8Size) (offset :: seen)

theorem nonemptyUTF8Size {text : String} (nonempty : text ≠ "") : 0 < text.toUTF8.size :=
  Nat.pos_of_ne_zero (fun empty => nonempty (String.utf8ByteSize_eq_zero_iff.mp empty))

/-- A negative native count leaves the scan unlimited. -/
def replacementBudget (count : Int) : Option Nat :=
  if count < 0 then none else some count.toNat

def replacementSites (source old : String) (count : Int) : List Nat :=
  let budget := replacementBudget count
  if empty : old = "" then collectInsertionSites source.toList budget 0 []
  else collectReplacementSites source.toUTF8 old.toUTF8 (nonemptyUTF8Size empty) budget 0 []

/-- Sum the retained gaps and replacement widths before allocating output bytes. -/
def replacementByteSize (sourceSize oldSize newSize : Nat) (cursor total : Nat) : List Nat → Nat
  | [] => total + (sourceSize - cursor)
  | offset :: rest =>
    replacementByteSize sourceSize oldSize newSize (offset + oldSize)
      (total + (offset - cursor) + newSize) rest

def renderReplacement (source new : ByteArray) (oldSize cursor : Nat)
    (built : ByteArray) : List Nat → ByteArray
  | [] => built ++ source.extract cursor source.size
  | offset :: rest =>
    renderReplacement source new oldSize (offset + oldSize)
      ((built ++ source.extract cursor offset) ++ new) rest

def stringReplaceResult (source old new : String) (count : Int) : Except Error Lists.Value := do
  if count = 0 ∨ old = new then return .string source
  let sites := replacementSites source old count
  if sites.isEmpty then return .string source
  let bytes := source.toUTF8
  let oldSize := old.toUTF8.size
  let insert := new.toUTF8
  checkSequenceSize (replacementByteSize bytes.size oldSize insert.size 0 0 sites)
  decodeString (renderReplacement bytes insert oldSize 0 ByteArray.empty sites) .invalidReplaceUTF8

def checkedReplaceCount : Option Lists.Value → Except Error Int
  | none => .ok (-1)
  | some value => checkedNativeMethodInt Error.stringReplaceCountType Error.stringReplaceCountOverflow value

def stringReplaceQuery (source : String) (old new : Lists.Value) (count : Option Lists.Value) :
    Except Error Lists.Value := do
  let .string old := old | throw (.stringReplaceArgumentType true old)
  let .string new := new | throw (.stringReplaceArgumentType false new)
  let limit ← checkedReplaceCount count
  stringReplaceResult source old new limit

def stringReplaceAt (source : String) (old new : Lists.Value) (count : Option Lists.Value) :
    Meaning Lists.Value :=
  fromExcept (stringReplaceQuery source old new count)

end Silmaril.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def stringAffixBound (start : Bool) (length : Nat) : Option Lists.Value → Except Error Nat :=
  checkedWindowBound (.stringAffixBoundType start) (.stringAffixBoundOverflow start) length
    (if start then 0 else length)

def affixTest (kind : StringAffix) (window candidate : List UInt8) : Bool :=
  match kind with
  | .prefix => candidate.isPrefixOf window
  | .suffix => candidate.isSuffixOf window

/-- A reached non-string tuple field fails. A match skips later fields. -/
def affixAlternatives (kind : StringAffix) (window : List UInt8) (position : Nat) :
    List Lists.Value → Except Error Bool
  | [] => .ok false
  | .string candidate :: rest =>
    if affixTest kind window candidate.toUTF8.toList then .ok true
    else affixAlternatives kind window (position + 1) rest
  | candidate :: _ => .error (.stringAffixElementType kind position candidate)

def affixPattern (heap : Heap) (kind : StringAffix) (window : List UInt8) :
    Lists.Value → Except Error Bool
  | .string candidate => .ok (affixTest kind window candidate.toUTF8.toList)
  | .tuple address => do
    let fields ← heap.tupleFields address
    affixAlternatives kind window 0 fields
  | value => .error (.stringAffixType kind value)

/-- The selected byte window need not be valid UTF-8 on its own. Compare
it without decoding it or creating any language string value. -/
def stringAffixQuery (heap : Heap) (kind : StringAffix) (receiver : String) (pattern : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Bool := do
  let bytes := receiver.toUTF8
  let first ← stringAffixBound true bytes.size start
  let last ← stringAffixBound false bytes.size stop
  affixPattern heap kind (bytes.extract first last).toList pattern

def stringAffixAt (kind : StringAffix) (receiver : String) (pattern : Lists.Value)
    (start stop : Option Lists.Value) : Meaning Lists.Value := fun state =>
  fromExcept ((stringAffixQuery state.heap kind receiver pattern start stop).map fun flag =>
    .scalar (.bool flag)) state

end Silmaril.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def stringSearchBound (kind : StringSearch) (start : Bool) (length : Nat) :
    Option Lists.Value → Except Error Nat :=
  checkedWindowBound (.stringSearchBoundType kind start) (.stringSearchBoundOverflow kind start)
    length (if start then 0 else length)

/-- Compare the candidate at an offset already checked to fit. -/
def byteMatchesAt (window needle : ByteArray) (offset : Nat) : Bool :=
  (window.extract offset (offset + needle.size)).data == needle.data

/-- Inspect only offsets at which the whole needle can fit, starting at the
selected end. Adjacent candidates are one byte apart, including overlaps. -/
def byteSearch (reverse : Bool) (window needle : ByteArray) : Option Nat :=
  let count := window.size + 1 - needle.size
  let offset := fun step => if reverse then count - 1 - step else step
  ((List.range count).find? fun step => byteMatchesAt window needle (offset step)).map offset

/-- Count leftmost nonoverlapping matches by resuming at the end of each hit.
Keep the same window for the entire scan. -/
def countByteMatches (window needle : ByteArray) (nonempty : 0 < needle.size) (offset total : Nat) : Nat :=
  if offset + needle.size ≤ window.size then
    if byteMatchesAt window needle offset then
      countByteMatches window needle nonempty (offset + needle.size) (total + 1)
    else
      countByteMatches window needle nonempty (offset + 1) total
  else total
termination_by window.size + 1 - offset

/-- Count UTF-8 units without constructing a string. A failed decode consumes
one byte, as in Go's rune iteration. -/
def countUTF8Runes (window : ByteArray) (offset total : Nat) : Nat :=
  if offset < window.size then
    match window.utf8DecodeChar? offset with
    | some c =>
      have := c.utf8Size_pos
      countUTF8Runes window (offset + c.utf8Size) (total + 1)
    | none => countUTF8Runes window (offset + 1) (total + 1)
  else total
termination_by window.size - offset

def byteCount (window needle : ByteArray) : Nat :=
  if nonempty : 0 < needle.size then countByteMatches window needle nonempty 0 0
  else countUTF8Runes window 0 0 + 1

/-- Go checks the required string before converting either optional bound. The
window stays in bytes, including when its endpoints cut through code points. -/
def stringSearchQuery (kind : StringSearch) (receiver : String) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Int := do
  let .string needle := needle | throw (.stringSearchNeedleType kind needle)
  let bytes := receiver.toUTF8
  let first ← stringSearchBound kind true bytes.size start
  let last ← stringSearchBound kind false bytes.size stop
  let window := bytes.extract first last
  if kind = .count then return Int.ofNat (byteCount window needle.toUTF8)
  match byteSearch kind.reverse window needle.toUTF8 with
  | some offset => return Int.ofNat (first + offset)
  | none => if kind.requiresMatch then throw (.substringNotFound kind) else return -1

def stringSearchAt (kind : StringSearch) (receiver : String) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Meaning Lists.Value :=
  fromExcept ((stringSearchQuery kind receiver needle start stop).map fun offset =>
    .scalar (.int offset))

end Silmaril.Languages.Starlark.Functions.Builtins

module

public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs
public import Silmaril.Languages.Starlark.Lists.Fnv32.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

namespace StringHash

def modulus : Int := 4294967296

def signed (word : Int) : Int :=
  if word < 2147483648 then word else word - modulus

/-- Stream the pinned Go scalar recurrence with a bounded word accumulator.
Decoded scalars cannot enter Go's `utf16.IsSurrogate` branch. Malformed bytes
visit U+FFFD using the same one-byte fallback as the codepoint views. -/
def scan (cursor : RuneCursor) (word : Int) : Int :=
  match _read : cursor.advance with
  | none => word % modulus
  | some (rune, rest) => scan rest ((31 * word + rune.toNat) % modulus)
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases _read

def bytes (source : Array UInt8) : Int := signed (scan ⟨⟨source⟩, 0⟩ 0)

end StringHash

/-- Public binary hash: widen the unsigned word to a nonnegative integer. -/
def binaryHash (payload : Array UInt8) : Int :=
  Int.ofNat (Fnv32.word ⟨payload⟩).toNat

/-- Public deterministic hash; not a dictionary key code or table hash. -/
def hashResult (value : Lists.Value) : Except Error Lists.Value :=
  match value.bytes? with
  | some payload => .ok (.scalar (.int (binaryHash payload)))
  | none =>
    match value.stringBytes? with
    | some bytes => .ok (.scalar (.int (StringHash.bytes bytes)))
    | none => .error (.builtinType .hash value)

def hashAt (value : Lists.Value) : Meaning Lists.Value := fromExcept (hashResult value)

end Silmaril.Languages.Starlark.Functions.Builtins

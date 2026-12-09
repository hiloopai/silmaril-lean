module

public import Silmaril.Machine.BNIL.Agreement.GetFixtures

@[expose] public section

namespace Silmaril.Machine.BNIL.Agreement

/-- Initialized input terminating within two bytes. A one-byte input imposes
no condition on the following address. Overlong encodings are included. -/
def ShortInput (s : State) (src : UInt64) (a b : UInt8) : Prop :=
  s.memory[src]? = some a ∧
  (¬ a < 128 → s.memory[src + 1]? = some b ∧ b < 128)

def readEvent (tag addr : UInt64) (byte : UInt8) (s : State) : State :=
  {s with trace := s.trace.push ⟨tag, .load, addr, 1, byte.toUInt64⟩}

def writeResult (tag dst word : UInt64) (s : State) : State :=
  ⟨storeBytes s.memory dst 8 .little word, s.trace.push ⟨tag, .store, dst, 8, word⟩⟩

def combine (a b : UInt8) : UInt64 :=
  ((a.toUInt64 <<< 7) &&& 0x3f80) ||| b.toUInt64

/-- Read the bytes described by ShortInput before the eight-byte output
store. The addresses may alias, and every access is checked in order. -/
def getShort (l : MemoryLayout) (tag src dst : UInt64) (a b : UInt8) (s : State) :
    Except String (UInt64 × State) := do
  unless l.valid do throw "invalid memory layout"
  checkAccess l src 1
  let t := readEvent tag src a s
  if a < 128 then
    checkAccess l dst 8
    return (1, writeResult tag dst a.toUInt64 t)
  else
    checkAccess l (src + 1) 1
    let u := readEvent tag (src + 1) b t
    checkAccess l dst 8
    return (2, writeResult tag dst (combine a b) u)

end Silmaril.Machine.BNIL.Agreement

module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

namespace Silmaril.Machine.BNIL.Agreement

/-- A single byte write, including its chronological trace entry. -/
def writeByte (tag addr value : UInt64) (s : State) : State :=
  let byte := mask 8 value
  ⟨storeBytes s.memory addr 1 .little byte, s.trace.push ⟨tag, .store, addr, 1, byte⟩⟩

/-- The short paths of sqlite3PutVarint. The low seven bits go to the
    second address *first* on the two-byte path. -/
def putShort (layout : MemoryLayout) (tag addr x : UInt64) (initial : State) :
    Except String (UInt64 × State) := do
  unless layout.valid do throw "invalid memory layout"
  if x ≤ 127 then
    checkAccess layout addr 1
    return (1, writeByte tag addr x initial)
  else
    checkAccess layout (addr + 1) 1
    let after := writeByte tag (addr + 1) (x &&& 127) initial
    checkAccess layout addr 1
    return (2, writeByte tag addr ((x >>> 7) ||| 128) after)

end Silmaril.Machine.BNIL.Agreement

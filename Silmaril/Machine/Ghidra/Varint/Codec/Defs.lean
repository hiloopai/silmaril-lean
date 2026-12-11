module

public import Silmaril.Machine.Ghidra.Varint.Codec.Decode
public import Silmaril.Machine.Ghidra.Varint.Codec.Run

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

/-- Eight scratch digits take 128 helper instructions plus five to
reach the helper from the public put. -/
def budget : Nat := 133

/-- System V argument registers. The get takes a result pointer in RSI. -/
def initial (entry : Entry) (l : Layout) (x : UInt64) : Regs :=
  { rdi := l.buffer, rsi := if entry = .get then l.result else x.toNat, rsp := l.rsp }

/-- Observe the C return type, unsigned byte for get and int for either put. -/
def returned (entry : Entry) (r : Regs) : UInt64 :=
  (r.rax % modulus (if entry = .get then 1 else 4)).toUInt64

/-- Lower-level invocation, also used for interpreter mutation tests. -/
def invoke (instructions : List Instr) (entry : Entry) (l : Layout) (x : UInt64)
    (s : State) (fuel : Nat := budget) : Except Fault (UInt64 × State) := do
  unless l.valid do throw .badLayout
  let (r, final) ← execute instructions l fuel entry.pc (initial entry l x) s
  return (returned entry r, final)

/-- For a supplied packet list, check the entire lift before executing. -/
def invokeChecked (raw : List Instr) (entry : Entry) (l : Layout) (x : UInt64)
    (s : State) (fuel : Nat := budget) : Except Fault (UInt64 × State) := do
  invoke (← decode raw) entry l x s fuel

/-- Execute sqlite3PutVarint, including its jump to putVarint64. -/
def runPut (x : UInt64) (s : State) (l : Layout := {}) : Except Fault (UInt64 × State) :=
  invoke code .put l x s

/-- Enter putVarint64 directly, including for one- and two-byte values. -/
def runHelper (x : UInt64) (s : State) (l : Layout := {}) : Except Fault (UInt64 × State) :=
  invoke code .helper l x s

/-- Execute sqlite3GetVarint on the caller's bytes. The word is stored
at l.result and the return value counts consumed bytes. -/
def runGet (s : State) (l : Layout := {}) : Except Fault (UInt64 × State) :=
  invoke code .get l 0 s

end Silmaril.Machine.Ghidra.Varint.Codec

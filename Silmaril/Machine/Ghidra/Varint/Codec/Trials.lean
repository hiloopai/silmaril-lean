module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Expected
public import Silmaril.Machine.Ghidra.Varint.Defs

/-! Executable comparisons of the pinned p-code with independent wire
and memory expectations. Execution itself does not import this module. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Codec

/-- Optional comparison with a model of the helper that reads scratch[0]
once to clear its continuation bit. Require the *entire* exact put outcome
before omitting operations 6, 8 and 10 of IMARK 59. Their positions are
relative to the event prefix, after n saves, a load and a store. -/
def projectPut? (helper : Bool) (l : Layout) (x : UInt64) (before : State)
    (actual : UInt64 × State) : Option (UInt64 × State) := do
  let .ok want := Expected.put helper l x before | none
  guard (actual == want)
  let (written, s) := actual
  let n := written.toNat
  if n == 9 || (!helper && n ≤ 2) then return actual
  let first := before.events.size + n + 2
  let events := s.events.extract 0 first ++ s.events.extract (first + 3) s.events.size
  return (written, { s with events })

namespace Trials

/-- Include either side of every seven-bit boundary and asymmetric words. -/
def words : List UInt64 :=
  [0, 1, 42, 300, 0xdeadbeef, 0x010000000000002a, 0x5555555555555555,
    0xaaaaaaaaaaaaaaaa, 0xfffffffffffffffe, 0xffffffffffffffff] ++
  (List.range 9).flatMap fun i =>
    let cut := (128 ^ (i + 1) : Nat).toUInt64
    [cut - 1, cut, cut + 1]

/-- Readback by the test harness produces no events. -/
def bytes? (s : State) (addr size : Nat) : Option (List UInt8) := do
  guard (s.base ≤ addr)
  (List.range size).mapM fun i => s.bytes[addr - s.base + i]?.join

structure Observation where
  written : UInt64
  consumed : UInt64
  groups : UInt64
  afterPut : State
  final : State
  deriving Repr

/-- Thread the actual caller through put, get and length. Check the
intermediate state, the result bytes, and the entire raw observation. -/
def replay (helper : Bool) (l : Layout) (x : UInt64) (s : State) :
    Except String Observation := do
  let put ← (if helper then runHelper x s l else runPut x s l).mapError reprStr
  let want ← (Expected.put helper l x s).mapError reprStr
  unless put == want do throw "put state or count differs"
  let wire := Expected.encode x
  unless bytes? put.2 l.buffer wire.length == some wire do throw "wire bytes differ"
  let get ← (runGet put.2 l).mapError reprStr
  let back ← (Expected.get l want.2).mapError reprStr
  unless get == back do throw "get state or count differs"
  let result := (List.range 8).map fun i => (x.toNat / 256^i).toUInt8
  unless bytes? get.2 l.result 8 == some result do throw "decoded word differs"
  let (groups, final) ← (runLength x get.2).mapError reprStr
  unless final == get.2 && groups == measured x && put.1 == min groups 9 && get.1 == put.1 do
    throw "length observation differs"
  return ⟨put.1, get.1, groups, put.2, final⟩

end Trials

end Silmaril.Machine.Ghidra.Varint.Codec

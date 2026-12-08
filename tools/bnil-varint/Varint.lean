module

public import Silmaril.Machine.BNIL.Defs

@[expose] public section

open Silmaril.Machine.BNIL

namespace BnilVarint

structure VarintLayout where
  buffer : MemRegion
  result : MemRegion
  scratch : MemRegion
  deriving BEq, Repr, Inhabited

def VarintLayout.toMemoryLayout (layout : VarintLayout) : MemoryLayout :=
  ⟨[layout.buffer, layout.result, layout.scratch]⟩

inductive Phase where
  | encode | decode | measure
  deriving BEq, Repr, Inhabited

def Phase.code : Phase → UInt64
  | .encode => 0 | .decode => 1 | .measure => 2

structure WriteBounds where
  bufWriteCount : Nat
  bufWriteMinOffset : Nat
  bufWriteMaxOffset : Nat
  bufWriteOobCount : Nat
  exactCoverage : Bool
  scratchInBounds : Bool
  deriving BEq, Repr, Inhabited

structure VarintRunResult where
  trapped : Bool := false
  putRet : UInt64 := 0
  getRet : UInt64 := 0
  lenRet : UInt64 := 0
  decoded : UInt64 := 0
  encoded : Array UInt8 := #[]
  trace : Array MemEvent := #[]
  observation : WriteBounds := ⟨0, 0, 0, 0, false, false⟩
  deriving BEq, Repr, Inhabited

/-- An invocation adapter binds function IDs and the incoming frame address.
The interpreter and emitters treat all parameters as ordinary scalar slots. -/
structure VarintABI where
  put : Nat
  helper : Nat
  get : Nat
  length : Nat
  frame : UInt64
  deriving Inhabited, Repr

def fixtureABI : VarintABI := ⟨0, 1, 2, 3, 0x4000⟩

def fixtureLayout : VarintLayout := ⟨⟨0x1000, 9⟩, ⟨0x2000, 8⟩, ⟨0x3ff6, 10⟩⟩

def observeBounds (layout : VarintLayout) (count : Nat) (trace : Array MemEvent) :
    WriteBounds := Id.run do
  let mut addresses : Array Nat := #[]
  let mut oob := 0
  let mut scratch := true
  for event in trace do
    if event.tag == Phase.encode.code && event.op == .store then
      if layout.buffer.contains event.addr event.width then
        for i in [:event.width] do
          addresses := addresses.push ((event.addr - layout.buffer.base).toNat + i)
      else if !layout.scratch.contains event.addr event.width then
        oob := oob + event.width
    if event.tag == Phase.encode.code && (event.op == .load || !layout.buffer.contains event.addr event.width) then
      scratch := scratch && layout.scratch.contains event.addr event.width
  let min := addresses.foldl Nat.min (addresses[0]?.getD 0)
  let max := addresses.foldl Nat.max 0
  return ⟨addresses.size, min, max, oob,
    addresses.size == count && (List.range count).all (addresses.contains ·), scratch⟩

def invocations (abi : VarintABI) (layout : VarintLayout) (word : UInt64) (direct : Bool) :
    List Invocation :=
  [⟨Phase.encode.code, if direct then abi.helper else abi.put, [layout.buffer.base, word, abi.frame]⟩,
   ⟨Phase.decode.code, abi.get, [layout.buffer.base, layout.result.base, abi.frame]⟩,
   ⟨Phase.measure.code, abi.length, [word, abi.frame]⟩]

def runVarint (p : Program) (layout : VarintLayout) (abi : VarintABI) (word : UInt64)
    (direct : Bool := false) : Except String VarintRunResult := do
  let result ← runInvocations p layout.toMemoryLayout (invocations abi layout word direct)
  let #[count, got, len] := result.returns | throw "expected three invocations"
  unless count.toNat <= layout.buffer.size && count <= 9 do throw "result exceeds buffer"
  unless layout.result.size >= 8 do throw "result region is too small"
  let encoded ← (List.range count.toNat).toArray.mapM fun i =>
    match result.state.memory[layout.buffer.base + i.toUInt64]? with
    | some byte => pure byte
    | none => throw "encoder left an unwritten output byte"
  let decoded ← loadBytes result.state.memory layout.result.base 8 .little
  return {
    putRet := count, getRet := got, lenRet := len, decoded, encoded,
    trace := result.state.trace, observation := observeBounds layout count.toNat result.state.trace }

def boundaries (width : Nat) : List UInt64 :=
  let lo : Nat := if width == 1 then 0 else 2^(7 * (width - 1))
  let hi : Nat := 2^(7 * width) - 1
  [lo.toUInt64, ((lo + hi) / 2).toUInt64, hi.toUInt64]

def cases : List (UInt64 × Bool) :=
  let ordinary := (List.range 8).flatMap (fun i => boundaries (i + 1))
  let wide : List UInt64 :=
    [0x0100000000000000, 0x0100000000000001, 0x0102030405060708,
     0x7ffffffffffffffe, 0x7fffffffffffffff, 0x8000000000000000,
     0x8000000000000001, 0xff00000000000000, 0xfffffffffffffffe, 0xffffffffffffffff]
  (ordinary ++ wide).map (·, false) ++
    [(0x4000, true), (0x00ffffffffffffff, true), (0x8000000000000000, true)]

end BnilVarint

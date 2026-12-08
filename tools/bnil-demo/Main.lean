module

import Fixture
import Import
import Varint
import Silmaril.Machine.BNIL.Sail
import Silmaril.Machine.BNIL.VeIR

namespace BnilDemo

open Silmaril.Machine.BNIL BnilVarint

private structure Observation where
  returns : Array UInt64
  snapshot : List (Option UInt8)
  trace : Array MemEvent

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def checked {α : Type} (where_ : String) (result : Except String α) : IO α :=
  IO.ofExcept (result.mapError fun error => s!"{where_}: {error}")

private def source (p : Program) (layout : MemoryLayout) (calls : List Invocation) :
    Except String Observation := do
  let r ← runInvocations p layout calls
  return ⟨r.returns, VeIRCore.expectedSnapshot layout r.state.memory, r.state.trace⟩

private def sail (p : SailIR.SailProgram) (layout : MemoryLayout) (calls : List Invocation) :
    Except String Observation := do
  let r ← SailIR.execInvocations p layout calls
  return ⟨r.returns, r.state.snapshot.toList, r.state.trace⟩

private def executeVeIR (label : String) (module_ : VeIRCore.VeIRModule) (layout : MemoryLayout)
    (calls : List Invocation) (capacity : Nat) : IO (Bool × Observation) := do
  let wire ← checked s!"{label} / VeIR CFG" (VeIRCore.exec module_ 1000000)
  let (trap, returns, bytes, trace) ← checked s!"{label} / VeIR wire"
    (VeIRCore.decodeWire layout calls capacity wire)
  return (trap, ⟨returns, bytes, trace⟩)

private def agree (label : String) (expected actual : Observation) : IO Unit := do
  require (expected.returns == actual.returns) s!"{label}: return values differ"
  require (expected.snapshot == actual.snapshot) s!"{label}: flat byte snapshots differ"
  require (expected.trace == actual.trace) s!"{label}: ordered memory events differ"

private def byteHex (b : UInt8) : String :=
  let digits := Nat.toDigits 16 b.toNat
  String.ofList (List.replicate (2 - digits.length) '0' ++ digits)

private def reportLen (word : UInt64) : Nat :=
  ((List.range 9).find? fun i => word.toNat < 2 ^ (7 * (i + 1))).map (· + 1) |>.getD 10

private def checkVarint (label : String) (word : UInt64) (o : Observation) : IO Unit := do
  let #[put, got, len] := o.returns | throw (IO.userError s!"{label}: expected three return values")
  let count := min 9 (reportLen word)
  require (put.toNat == count && got.toNat == count && len.toNat == reportLen word)
    s!"{label}: unexpected put/get/len counts {put}/{got}/{len}"
  require (o.snapshot.length == fixtureLayout.toMemoryLayout.totalSize)
    s!"{label}: wrong snapshot size"
  let initialized (bytes : List (Option UInt8)) := bytes.mapM fun byte =>
    match byte with
    | none => throw (IO.userError s!"{label}: missing output byte")
    | some b => pure b
  let encoded ← initialized (o.snapshot.take count)
  require ((o.snapshot.drop count |>.take (fixtureLayout.buffer.size - count)).all Option.isNone)
    s!"{label}: bytes beyond the encoded prefix are initialized"
  let result ← initialized (o.snapshot.drop fixtureLayout.buffer.size |>.take 8)
  let decoded := result.foldr (fun b (acc : UInt64) => (acc <<< 8) ||| b.toUInt64) (0 : UInt64)
  require (decoded == word) s!"{label}: decoded {decoded}, expected {word}"
  let writes := observeBounds fixtureLayout count o.trace
  require (writes.exactCoverage && writes.bufWriteOobCount == 0 && writes.scratchInBounds &&
    writes.bufWriteCount == count && writes.bufWriteMinOffset == 0 && writes.bufWriteMaxOffset + 1 == count)
    s!"{label}: encoder write bounds or scratch access differs: {repr writes}"
  let reads := encoded.zipIdx |>.map fun (byte, i) =>
    (⟨Phase.decode.code, .load, fixtureLayout.buffer.base + i.toUInt64, 1, byte.toUInt64⟩ : MemEvent)
  let resultWrite : MemEvent := ⟨Phase.decode.code, .store, fixtureLayout.result.base, 8, word⟩
  require ((o.trace.filter (·.tag == Phase.decode.code)).toList == reads ++ [resultWrite])
    s!"{label}: decoder failed to read the prefix and store the result"
  require (o.trace.all (fun event => event.tag == Phase.encode.code || event.tag == Phase.decode.code))
    s!"{label}: unexpected memory access outside encode/decode"

private def keyRows : List (String × UInt64) :=
  [("0", 0), ("127", 127), ("128", 128), ("16383", 16383), ("16384", 16384),
   ("2^63 - 1", 0x7fffffffffffffff), ("2^63", 0x8000000000000000), ("2^64 - 1", 0xffffffffffffffff)]

private def pad (s : String) (width : Nat) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

private def runFixtures (dir : System.FilePath) : IO Unit := do
  IO.println "1. Bundled Binary Ninja SQLite varints"
  let json ← Fixture.read dir
  IO.println "   SHA-256 verified for varint ELF and varint.json"
  let layout := fixtureLayout.toMemoryLayout
  let capacity := 48
  let mut observations : Std.HashMap (UInt64 × Bool) Observation := {}
  let mut total := 0
  let mut events := 0
  for tier in tiers do
    let name := match tier with | .llil => "LLIL" | .mlilSSA => "MLIL SSA" | .hlilSSA => "HLIL SSA"
    let p ← checked name (importTier tier json)
    let compiled := Sail.compile p
    let mut tierEvents := 0
    let mut sizes := #[]
    for (word, direct) in cases do
      let label := s!"{name} / {word} / direct helper = {direct}"
      let calls := invocations fixtureABI fixtureLayout word direct
      let expected ← checked s!"{label} / BNIL" (source p layout calls)
      let sailor ← checked s!"{label} / Sail IR" (sail compiled layout calls)
      let lowered ← checked s!"{label} / VeIR lower" (VeIR.lower p layout calls capacity)
      let (trap, veir) ← executeVeIR label lowered layout calls capacity
      require (!trap) s!"{label}: unexpected VeIR application trap"
      agree s!"{label} / Sail IR" expected sailor
      agree s!"{label} / VeIR CFG" expected veir
      checkVarint label word expected
      if !direct then
        sizes := sizes.push expected.returns[0]!.toNat
      if tier == .llil then
        observations := observations.insert (word, direct) expected
      else
        let some first := observations[(word, direct)]? |
          throw (IO.userError s!"{label}: missing LLIL observation")
        agree s!"{label} / cross-tier" first expected
      tierEvents := tierEvents + expected.trace.size
    require (cases.length == 37 && (List.range 9).all (fun i => sizes.contains (i + 1)))
      s!"{name}: incomplete trial domain"
    IO.println s!"   {pad name 8}  37 trials   {tierEvents} ordered events   all 27 snapshot bytes matched"
    total := total + cases.length
    events := events + tierEvents
  require (total == 111 && events == 2199) "unexpected checksum-pinned replay totals"
  IO.println "\n   Input        Put/Get/Len   Encoded bytes"
  for (name, word) in keyRows do
    let some o := observations[(word, false)]? | throw (IO.userError s!"missing boundary row {name}")
    let encoded := (o.snapshot.take o.returns[0]!.toNat).filterMap id
    let counts := String.intercalate "/" (o.returns.toList.map toString)
    IO.println s!"   {pad name 11}  {pad counts 12}  {String.intercalate " " (encoded.map byteHex)}"
  IO.println s!"   {total} trials · {events} matched memory events · 0 mismatches"
  IO.println "   BNIL / Sail IR / VeIR CFG agree within and across tiers"

private def edgeLayout : MemoryLayout := ⟨[⟨0x1000, 8⟩]⟩

private def shiftFn (op : Binary) (countWidth : Nat) : Function :=
  ⟨[0, 1], 2, #[⟨0, [], [], .ret (.binary op (.var 8 0) (.var countWidth 1))⟩]⟩

private def shifts : Program := ⟨#[shiftFn .shl 64, shiftFn .lshr 64, shiftFn .ashr 64, shiftFn .shl 1]⟩

private def shiftCalls : List Invocation :=
  [⟨0, 0, [3, 8]⟩, ⟨1, 1, [0x80, 64]⟩, ⟨2, 2, [0x80, 8]⟩, ⟨3, 2, [0x7f, 8]⟩, ⟨4, 3, [3, 1]⟩]

private def mixed : Program := ⟨#[
  ⟨[0], 7, #[⟨0, [], [.assign 1 (.literal 64 0x1234)], .br 1⟩,
    ⟨1, [⟨0, [(0, 1)]⟩, ⟨1, [(0, 0)]⟩, ⟨5, [(0, 6)]⟩],
      [.store 2 .big (.literal 64 0x1000) (.var 16 0), .store 2 .little (.literal 64 0x1002) (.var 16 0),
       .load 2 2 .little (.literal 64 0x1000), .load 3 2 .big (.literal 64 0x1002), .call 4 1 [.var 8 1]],
      .ret (.select (.literal 1 1) (.binary .add (.binary .add (.var 64 2) (.var 64 3)) (.var 64 4))
        (.var 64 5))⟩]⟩,
  ⟨[0], 1, #[⟨0, [], [], .tailCall 2 [.var 8 0]⟩]⟩,
  ⟨[0], 1, #[⟨0, [], [], .ret (.binary .add (.cast .sext 64 (.var 8 0)) (.cast .zext 64 (.var 8 0)))⟩]⟩]⟩

private def traps : Program := ⟨#[
  ⟨[], 0, #[⟨0, [], [.store 2 .little (.literal 64 0x1007) (.literal 16 1)], .ret (.literal 8 0)⟩]⟩,
  ⟨[], 1, #[⟨0, [], [.load 0 1 .little (.literal 64 0x1000)], .ret (.var 8 0)⟩]⟩,
  ⟨[], 1, #[⟨0, [], [], .ret (.var 8 0)⟩]⟩,
  ⟨[], 0, #[⟨0, [], [], .trap⟩]⟩]⟩

private def checkEdge (label : String) (p : Program) (compiled : SailIR.SailProgram)
    (lowered : VeIRCore.VeIRModule) (calls : List Invocation) (capacity : Nat) : IO Observation := do
  let expected ← checked s!"{label} / BNIL" (source p edgeLayout calls)
  let actual ← checked s!"{label} / Sail IR" (sail compiled edgeLayout calls)
  let (trap, cfg) ← executeVeIR label lowered edgeLayout calls capacity
  require (!trap) s!"{label}: unexpected VeIR application trap"
  agree s!"{label} / Sail IR" expected actual
  agree s!"{label} / VeIR CFG" expected cfg
  return expected

private def expectError {α : Type} (label expected : String) (result : Except String α) : IO Unit := do
  match result with
  | .error actual => require (actual == expected) s!"{label}: expected {expected}, got {actual}"
  | .ok _ => throw (IO.userError s!"{label}: expected {expected}, got success")

private def enforceCapacity (capacity : Nat) (result : Except String Observation) : Except String Observation := do
  let o ← result
  if capacity < o.trace.size then throw "trace capacity exceeded"
  return o

private def runEdges : IO (SailIR.SailProgram × VeIRCore.VeIRModule) := do
  IO.println "\n2. Edge cases, traps and LLVM shift UB"
  let shiftSail := Sail.compile shifts
  let shiftVeIR ← checked "shifts / VeIR lower" (VeIR.lower shifts edgeLayout shiftCalls 0)
  let shifted ← checkEdge "shifts" shifts shiftSail shiftVeIR shiftCalls 0
  require (shifted.returns == #[0, 0, 255, 0, 6]) "wrong shift results"
  IO.println "   shl(3, 8), lshr(128, 64), ashr(128, 8), ashr(127, 8), shl(3, 1:i1)"
  IO.println s!"   → {shifted.returns.toList} in all three engines (i8 results, zero LLVM UB)"
  let negative := VeIRCore.evalBin .shl VeIRCore.w64 1 64
  expectError "unguarded shift" "LLVM shift UB" negative
  IO.println "   Raw VeIRCore.evalBin .shl w64 1 64 → error \"LLVM shift UB\""
  let calls : List Invocation := [⟨17, 0, [0x80]⟩, ⟨42, 0, [0x7f]⟩]
  let mixedSail := Sail.compile mixed
  let mixedVeIR ← checked "mixed / VeIR lower" (VeIR.lower mixed edgeLayout calls 8)
  let data ← checkEdge "mixed" mixed mixedSail mixedVeIR calls 8
  require (data.returns == #[0x6824, 0x6922] && data.trace.size == 8 &&
    data.snapshot == [some 0x12, some 0x34, some 0x34, some 0x12, none, none, none, none])
    "wrong mixed-endian, cast, phi or call result"
  IO.println "   Mixed endian, sext/zext, simultaneous phi swap, lazy select, call → tail call"
  IO.println "   → returns [0x6824, 0x6922], snapshot [12 34 34 12 -- -- -- --], 8 ordered events"
  let trapSail := Sail.compile traps
  for (id, expected) in [(0, "out-of-bounds access at 4103 width 2"), (1, "uninitialized byte at 4096"),
      (2, "read of undefined local 0"), (3, "explicit trap")] do
    let calls : List Invocation := [⟨0, id, []⟩]
    expectError "BNIL" expected (source traps edgeLayout calls)
    expectError "Sail IR" expected (sail trapSail edgeLayout calls)
    let lowered ← checked "trap / VeIR lower" (VeIR.lower traps edgeLayout calls 4)
    let (trapped, o) ← executeVeIR expected lowered edgeLayout calls 4
    require (trapped && o.trace.isEmpty && o.snapshot.all Option.isNone)
      s!"{expected}: expected clean VeIR trap before effects"
    IO.println s!"   {expected} → same BNIL/Sail error, VeIR trap = 1"
  let capacity := 1
  expectError "bounded BNIL observation" "trace capacity exceeded"
    (enforceCapacity capacity (source mixed edgeLayout calls))
  expectError "bounded Sail IR observation" "trace capacity exceeded"
    (enforceCapacity capacity (sail mixedSail edgeLayout calls))
  let lowered ← checked "overflow / VeIR lower" (VeIR.lower mixed edgeLayout calls capacity)
  let (trapped, overflow) ← executeVeIR "trace capacity" lowered edgeLayout calls capacity
  require (trapped && overflow.trace == data.trace.extract 0 capacity) "unexpected VeIR overflow wire"
  IO.println "   Trace capacity 1 → bounded BNIL/Sail observation rejects 8 events, VeIR trap = 1"
  IO.println "   VeIR trap wires returned successfully with zero LLVM UB"
  return (shiftSail, shiftVeIR)

private def showPreviews (compiled : SailIR.SailProgram) (lowered : VeIRCore.VeIRModule) : IO Unit := do
  IO.println "\n3. Actual emitted Sail and LLVM-dialect MLIR"
  let sailText := Sail.emit shifts edgeLayout [shiftCalls]
  let veirText ← checked "VeIR preview" (VeIR.emit shifts edgeLayout shiftCalls 0)
  require (sailText == Sail.renderProgram compiled edgeLayout ++ Sail.harness edgeLayout [shiftCalls] &&
    veirText == VeIR.print lowered) "preview differs from executed IR"
  let some sailLine := (sailText.splitOn "\n").find? (fun l => l.contains "then" && l.contains "sail_shiftleft" &&
      l.contains "shift_count >= 8") | throw (IO.userError "missing Sail overshift guard")
  let lines := veirText.splitOn "\n"
  let some shl := lines.findIdx? (·.contains "\"llvm.shl\"") |
    throw (IO.userError "missing VeIR shift preview")
  let guarded := (lines.drop (shl - 3)).take 5
  require (guarded.any (·.contains "\"llvm.icmp\"") && guarded.any (·.contains "\"llvm.select\"") &&
    guarded.any (·.contains "\"llvm.shl\"")) "missing guarded VeIR shift preview"
  IO.println "   Sail 0.20.0"
  IO.println sailLine
  IO.println "   LLVM dialect"
  for line in guarded do
    IO.println line

public def run (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: bnil-demo FIXTURE_DIR")
  runFixtures (System.FilePath.mk dir)
  let (compiled, lowered) ← runEdges
  showPreviews compiled lowered

end BnilDemo

public def main (args : List String) : IO Unit := BnilDemo.run args

module

import Import
import Silmaril.Machine.BNIL.VeIR
import Silmaril.Machine.BNIL.VeIRFuel

open Silmaril.Machine.BNIL

namespace Replay

def memory : MemoryLayout := ⟨[⟨0xfffffffffffffff8, 8⟩, ⟨0x1234, 2⟩]⟩
def calls : List Invocation := [⟨0xffffffffffffffff, 0, []⟩]

/-- Mutate a valid wire with at least one byte and one event. -/
def rejectMutations (c : VeIR.Plan.Config) (wire : List UInt64) : IO Unit := do
  let malformed := [wire.drop 1, wire.set 0 2, wire.set c.byteBase 257,
    wire.set c.count (c.capacity + 1).toUInt64, wire.set (c.count + 1) 0,
    wire.set (c.count + 1) ((c.calls.length.toUInt64 <<< 9) ||| 1)]
  for bad in malformed do
    let .error _ := VeIRCore.decodeWire c.layout c.calls c.capacity bad
      | throw (IO.userError "decoder accepted a malformed wire")

def writeTrial (dir : System.FilePath) (name : String) (m : VeIRCore.VeIRModule)
    (wire : List UInt64) : IO Unit := do
  IO.FS.writeFile (dir / s!"{name}.mlir") (VeIR.print m)
  IO.FS.writeFile (dir / s!"{name}.wire") (String.intercalate " " (wire.map toString))

/-- Check the source against the decoded typed execution before handing the
    very same CFG and its complete raw wire to the external interpreter. -/
def trial (dir : System.FilePath) (name : String) (p : Program)
    (inv : List Invocation := calls) (layout : MemoryLayout := memory) (cap : Nat := 4)
    (returns : Option (List UInt64) := none) (trap : Option String := none)
    (fuel : Nat := 100000) : IO Unit := do
  let c : VeIR.Plan.Config := ⟨p, layout, inv, cap⟩
  IO.ofExcept p.validate
  unless layout.valid && VeIR.Plan.checkSites c do throw (IO.userError s!"{name} invalid input")
  let m ← IO.ofExcept (VeIR.lower p layout inv cap)
  -- Choose a source budget covered by the static trace bound on trapping probes.
  let sourceFuel := if trap.isSome then cap / inv.length else fuel
  let wire ← IO.ofExcept (VeIRCore.exec m (VeIR.fuelBound m inv sourceFuel))
  let (flag, results, bytes, trace) ← IO.ofExcept (VeIRCore.decodeWire layout inv cap wire)
  match runInvocations p layout inv {} sourceFuel, trap with
  | .ok src, none =>
    unless !flag && results == src.returns && returns.all (· == results.toList) &&
        bytes == VeIRCore.expectedSnapshot layout src.state.memory &&
        trace == src.state.trace && trace.size ≤ cap do
      throw (IO.userError s!"{name} source and target mismatch")
    unless bytes.isEmpty || trace.isEmpty do rejectMutations c wire
  | .error msg, some reason =>
    unless flag && msg.startsWith reason && msg != "instruction budget exhausted" &&
        inv.length * sourceFuel ≤ cap do
      throw (IO.userError s!"{name} source error {msg}, target trap flag {flag}")
  | .error msg, none => throw (IO.userError s!"{name} unexpected source error {msg}")
  | .ok _, some _ => throw (IO.userError s!"{name} expected a source trap")
  writeTrial dir name m wire

def tiny (body : List Stmt) (term : Term) : Function :=
  ⟨[], 2, #[⟨0, [], body, term⟩]⟩

def single (body : List Stmt) (term : Term) : Program := ⟨#[tiny body term]⟩

def lit (n : UInt64) : Expr := .literal 64 n

def addr : Expr := lit 0xfffffffffffffff8

def reject (reason : String) (p : Program) (layout : MemoryLayout := memory)
    (inv : List Invocation := calls) (cap : Nat := 4) : IO Unit := do
  let .error _ := VeIR.lower p layout inv cap
    | throw (IO.userError s!"lowering failed to reject {reason}")

def smoke (dir : System.FilePath) : IO Unit := do
  trial dir "explicit" (single [] .trap) (trap := some "explicit trap")
  trial dir "undefined" (single [] (.ret (.var 64 0))) (trap := some "read of undefined local")
  trial dir "unwritten" (single [.store 1 .little addr (.literal 8 99), .load 0 2 .big addr]
    (.ret (.var 16 0))) (trap := some "uninitialized byte")
  trial dir "oob" (single [.load 0 2 .little (lit 0xffffffffffffffff)] (.ret (.var 16 0)))
    (trap := some "out-of-bounds access")
  let choose (c : UInt64) := single [] (.ret (.select (.literal 1 c) (lit 99) (.var 64 0)))
  trial dir "selected" (choose 1) (returns := some [99])
  trial dir "notSelected" (choose 0) (trap := some "read of undefined local")
  trial dir "noCalls" ⟨#[]⟩ [] ⟨[]⟩ 0 (some [])
  let shifted := Expr.binary .ashr (.literal 5 17) (lit 64)
  trial dir "overshift" (single [] (.ret shifted)) (returns := some [31])
  let p : Program := ⟨#[
    tiny [.store 8 .big addr (lit 0x123456789abcdef0), .call 0 1 [lit 123]] (.ret (.var 64 0)),
    ⟨[1], 2, #[⟨7, [], [], .tailCall 2 [.var 64 1]⟩]⟩,
    ⟨[0], 1, #[⟨3, [], [], .ret (.binary .add (.var 64 0) (lit 1))⟩]⟩,
    tiny [.load 1 8 .little addr] (.ret (.var 64 1))]⟩
  trial dir "acrossCalls" p (calls ++ [⟨0xabcdeffedcba, 3, []⟩]) memory 2
    (some [124, 0xf0debc9a78563412])
  let swap : Program := ⟨#[⟨[], 3, #[
    ⟨7, [], [.assign 0 (lit 42), .assign 1 (lit 50), .assign 2 (lit 3)], .br 1⟩,
    ⟨1, [⟨0, [(7, 1), (1, 1)]⟩, ⟨1, [(7, 0), (1, 0)]⟩],
       [.assign 2 (.binary .sub (.var 64 2) (lit 1))], .condBr (.binary .ne (.var 64 2) (lit 0)) 1 2⟩,
    ⟨2, [], [], .ret (.var 64 1)⟩]⟩]⟩
  trial dir "loopPhi" swap (returns := some [42])
  let undefPhi : Program := ⟨#[⟨[], 2, #[
    ⟨0, [], [.assign 0 (lit 12)], .br 1⟩,
    ⟨1, [⟨0, [(0, 1)]⟩], [], .ret (.var 64 0)⟩]⟩]⟩
  trial dir "undefPhi" undefPhi (trap := some "read of undefined local")
  let reused : Program := ⟨#[tiny [.assign 0 (lit 7)] (.ret (.var 64 0)), tiny [] (.ret (.var 64 0))]⟩
  trial dir "freshLocals" reused (calls ++ [⟨2, 1, []⟩]) (trap := some "read of undefined local")
  -- The final address is legal for a one-byte access. One trace record
  -- suffices even though source fuel is two. With zero slots the source
  -- still succeeds, but the target takes the trace-capacity guard.
  let last : UInt64 := 0xffffffffffffffff
  let edge : MemoryLayout := ⟨[⟨last, 1⟩]⟩
  let storeLast := single [.store 1 .little (lit last) (.literal 8 42)] (.ret (lit 7))
  let src ← IO.ofExcept (runInvocations storeLast edge calls {} 2)
  unless src.returns == #[7] && VeIRCore.expectedSnapshot edge src.state.memory == [some 42] &&
      src.state.trace == #[⟨last, .store, last, 1, 42⟩] do
    throw (IO.userError "unexpected maximum-address source result")
  trial dir "maxTight" storeLast calls edge 1 (some [7]) (fuel := 2)
  let limited ← IO.ofExcept (VeIR.lower storeLast edge calls 0)
  let wire ← IO.ofExcept (VeIRCore.exec limited (VeIR.fuelBound limited calls 2))
  let .ok (true, _, _, _) := VeIRCore.decodeWire edge calls 0 wire
    | throw (IO.userError "trace capacity guard failed")
  writeTrial dir "maxUndersized" limited wire
  -- The source can run with arbitrary state, but lowering starts fresh.
  let layout : MemoryLayout := ⟨[⟨0, 1⟩]⟩
  let seeded : State := ⟨({} : Memory).insert 0 42, #[⟨7, .store, 0, 1, 42⟩]⟩
  let kept ← IO.ofExcept (runInvocations ⟨#[]⟩ layout [] seeded 0)
  unless kept.state.memory[(0 : UInt64)]? == some 42 && kept.state.trace == seeded.trace do
    throw (IO.userError "empty source calls failed to preserve the supplied initial state")
  trial dir "emptyFresh" ⟨#[]⟩ [] layout 0 (some []) (fuel := 0)
  -- The checker expands every syntactic call site, even in a dead block.
  let dead : Program := ⟨#[⟨[], 0, #[⟨0, [], [], .ret (lit 7)⟩, ⟨1, [], [], .tailCall 0 []⟩]⟩]⟩
  IO.ofExcept dead.validate
  let finished ← IO.ofExcept (runInvocations dead memory calls {} 1)
  unless finished.returns == #[7] && !VeIR.Plan.checkSites ⟨dead, memory, calls, 4⟩ do
    throw (IO.userError "unexpected dead-recursion validation result")
  reject "recursive tail call in a dead block" dead
  let forever := single [] (.br 0)
  let .error "instruction budget exhausted" := runInvocations forever memory calls {} 10
    | throw (IO.userError "source fuel error conflated")
  let m ← IO.ofExcept (VeIR.lower forever memory calls 4)
  let .error "VeIR instruction budget exhausted" := VeIRCore.exec m 2000
    | throw (IO.userError "target fuel error conflated")
  reject "bad width" (single [] (.ret (.literal 0 17)))
  reject "wrong argument count" (single [] (.ret (lit 9))) memory [⟨0, 0, [1]⟩]
  reject "unknown callee" (single [] (.tailCall 1 []))
  reject "cyclic call" (single [] (.tailCall 0 []))
  reject "overlap" p ⟨[⟨17, 2⟩, ⟨18, 2⟩]⟩
  reject "trace budget exceeds encoding" p memory calls (2^63)

end Replay

open BnilVarint

public def main (args : List String) : IO Unit := do
  let [fixture, output] := args | throw (IO.userError "usage: bnil-veir-replay FIXTURE.json OUTPUT_DIR")
  let dir := System.FilePath.mk output
  IO.FS.createDirAll dir
  Replay.smoke dir
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile fixture))
  for tier in tiers do
    let p ← IO.ofExcept (importTier tier json)
    for ((word, direct), i) in cases.zipIdx do
      let inv := invocations fixtureABI fixtureLayout word direct
      Replay.trial dir s!"{tier.name}-{i}" p inv fixtureLayout.toMemoryLayout 48
  IO.println "Typed replay passed, including trap, malformed input, wire mutation and fuel checks."

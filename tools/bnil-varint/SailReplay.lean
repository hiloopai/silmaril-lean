module

import Import
import Silmaril.Machine.BNIL.Sail
-- Load executable definitions for lean --run as well as the ordinary imports.
meta import Import
meta import Silmaril.Machine.BNIL.Sail

open BnilVarint Silmaril.Machine.BNIL

private def bits (digits : Nat) (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  "0x" ++ (String.ofList (List.replicate (digits - ds.length) '0' ++ ds)).toUpper

/-- Compare every AST result with BNIL by address, then write the complete
    expected CSV for the native run, including unwritten and scratch bytes. -/
private def replay (out : System.FilePath) (name : String) (p : Program) (layout : MemoryLayout)
    (trials : List (List Invocation)) (fuel : Nat := 100000)
    (trap : Option (String × String) := none) (beforeTrap : String := "") : IO Unit := do
  let model ← IO.ofExcept (Sail.emitChecked p layout trials fuel)
  unless model == Sail.emit p layout trials fuel do
    throw (IO.userError s!"{name}: checked and raw emission differ")
  IO.FS.writeFile (out / s!"{name}.sail") model
  let result := SailIR.execTrials (Sail.compile p) layout trials fuel
  if let some (reason, assertion) := trap then
    let [calls] := trials | throw (IO.userError "expected a single trapping trial")
    let .error src := runInvocations p layout calls {} fuel | throw (IO.userError s!"{name}: BNIL succeeded")
    let .error ir := result | throw (IO.userError s!"{name}: SailIR succeeded")
    unless src == reason && ir == reason do
      throw (IO.userError s!"{name}: expected {reason}, got BNIL {src} and SailIR {ir}")
    -- The native probe also checks output already printed before the assertion.
    -- Neither Except result exposes partial output.
    IO.FS.writeFile (out / s!"{name}.csv") beforeTrap
    IO.FS.writeFile (out / s!"{name}.trap") s!"Assertion failed: BNIL {assertion}\n"
    return
  let results ← IO.ofExcept result
  unless trials.length == results.length do throw (IO.userError s!"{name}: wrong trial count")
  let csv ← IO.FS.Handle.mk (out / s!"{name}.csv") .write
  for ((calls, ir), i) in (trials.zip results).zipIdx do
    let src ← IO.ofExcept (runInvocations p layout calls {} fuel)
    let snapshot := layout.regions.flatMap fun r =>
      (List.range r.size).map fun j => src.state.memory[r.base + j.toUInt64]?
    unless src.returns == ir.returns && src.state.trace == ir.trace && snapshot == ir.snapshot do
      throw (IO.userError s!"{name}/{i}: BNIL and SailIR disagree")
    for e in ir.trace do
      csv.putStrLn s!"event,{e.tag},{e.op.code},{bits 16 e.addr.toNat},{e.width},{bits 16 e.value.toNat}"
    csv.putStrLn (String.intercalate "," (["trial", toString i] ++ ir.returns.toList.map toString))
    let bytes := ir.snapshot.map fun b => (b.map fun v => bits 2 v.toNat).getD "-"
    csv.putStrLn (String.intercalate "," (["mem", toString i] ++ bytes))

private def one (body : List Stmt) (ret : Expr) : Program :=
  ⟨#[⟨[], 1, #[⟨0, [], body, .ret ret⟩]⟩]⟩

-- Five ticks on the successful path. The parallel swap reads both original
-- arguments, and the undefined phi source is safe in the unselected arm.
private def calls : Program := ⟨#[
  ⟨[2, 0], 4, #[
    ⟨7, [], [], .condBr (.var 1 0) 2 3⟩,
    ⟨2, [⟨2, [(7, 0)]⟩, ⟨0, [(7, 2)]⟩, ⟨1, [(7, 3)]⟩],
      [.call 3 1 [.var 64 0, .var 64 2]], .ret (.select (.literal 1 1) (.var 64 3) (.var 64 1))⟩,
    ⟨3, [], [], .trap⟩]⟩,
  ⟨[0, 1], 2, #[⟨0, [], [], .tailCall 2 [.var 64 0, .var 64 1]⟩]⟩,
  ⟨[0, 1], 2, #[⟨0, [], [], .ret (.binary .sub (.var 64 0) (.var 64 1))⟩]⟩]⟩

private def layout : MemoryLayout := ⟨[⟨0xfffffffffffffff8, 8⟩, ⟨1, 3⟩, ⟨4, 6⟩]⟩

-- One tail transfer, two ticks per iteration, then a return. At 49999
-- iterations this consumes the default budget exactly.
private def countdown : Program := ⟨#[
  ⟨[0], 1, #[⟨0, [], [], .tailCall 1 [.var 64 0]⟩]⟩,
  ⟨[0], 1, #[
    ⟨7, [], [.assign 0 (.binary .sub (.var 64 0) (.literal 64 1))],
      .condBr (.binary .eq (.var 64 0) (.literal 64 0)) 8 7⟩,
    ⟨8, [], [], .ret (.var 64 0)⟩]⟩]⟩

-- A self-tail transfer swaps two parameters and discards the old local 1.
private def restart (result : Expr) : Program := ⟨#[⟨[2, 0, 3], 4, #[
  ⟨7, [], [], .condBr (.var 1 3) 8 9⟩,
  ⟨8, [], [.assign 1 (.literal 64 99)], .tailCall 0 [.var 64 0, .var 64 2, .literal 1 0]⟩,
  ⟨9, [], [], .ret result⟩]⟩]⟩

private def widths : Program :=
  let body := (List.range 8).flatMap fun i =>
    let w := i + 1
    let addr := Expr.literal 64 (0 - w.toUInt64)
    let value := Expr.literal (8 * w) 0xfedcba9876543200
    [Stmt.store w .big addr value, .load 0 w .little addr,
     .store w .little addr value, .load 0 w .big addr]
  ⟨#[⟨[], 1, #[⟨0, [], body, .ret (.var 64 0)⟩]⟩,
     ⟨[], 1, #[⟨0, [], [.load 0 8 .little (.literal 64 0xfffffffffffffff8)], .ret (.var 64 0)⟩]⟩]⟩

private def checkGuards : IO Unit := do
  let reject (p : Program) (l : MemoryLayout) (ts : List (List Invocation)) := do
    if let .ok _ := Sail.emitChecked p l ts then
      throw (IO.userError "checked emission accepted invalid input")
  reject ⟨#[⟨[], 0, #[]⟩]⟩ layout []
  reject calls ⟨[⟨0, 2⟩, ⟨1, 1⟩]⟩ []
  reject calls layout [[⟨0, 0, [42, 4]⟩], [⟨0, 3, []⟩]]
  reject calls layout [[⟨0, 0, [1, 2]⟩, ⟨0, 1, [1]⟩]]
  -- Exercise the C backend vector limit without allocating these arrays.
  let _ ← IO.ofExcept (Sail.emitChecked calls ⟨[⟨0, 2^31 - 1⟩]⟩ [])
  reject calls ⟨[⟨0, 2^30⟩, ⟨2^30, 2^30⟩]⟩ []
  reject calls ⟨[⟨0, 2^64⟩]⟩ []

public def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: SailReplay.lean OUTPUT_DIR")
  let out : System.FilePath := output
  checkGuards
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "fixtures/varint.json"))
  let trials := cases.map fun (word, direct) => invocations fixtureABI fixtureLayout word direct
  for tier in tiers do
    replay out tier.name (← IO.ofExcept (importTier tier json)) fixtureLayout.toMemoryLayout trials
  let empty : MemoryLayout := ⟨[]⟩
  let noArgs : List (List Invocation) := [[⟨0, 0, []⟩]]
  let ok : Invocation := ⟨1, 0, [42, 3]⟩
  let bad : Invocation := ⟨2, 0, [42, 4]⟩
  let shifted := Expr.binary .ashr (.literal 8 0x80) (.binary .shl (.literal 16 2) (.literal 64 2))
  replay out "empty" ⟨#[]⟩ empty []
  replay out "shift" (one [] shifted) empty noArgs
  replay out "calls" calls empty [[ok, ok]] 5
  -- Stream 65 events, then reset to a completely unwritten snapshot.
  replay out "widths" widths layout [[⟨~~~0, 0, []⟩, ⟨8, 0, []⟩, ⟨7, 1, []⟩], []]
  replay out "exact" countdown empty [[⟨0, 0, [49999]⟩]]
  let budget := some ("instruction budget exhausted", "instruction budget exhausted")
  replay out "exhausted" countdown empty [[⟨0, 0, [50000]⟩]] (trap := budget)
  let forever : Program := ⟨#[⟨[], 0, #[⟨0, [], [], .tailCall 0 []⟩]⟩]⟩
  replay out "self-loop" forever empty noArgs (trap := budget)
  let swap := [[Invocation.mk 0 0 [42, 3, 1]]]
  replay out "self-swap" (restart (.binary .sub (.var 64 0) (.var 64 2))) empty swap 5
  replay out "self-undefined" (restart (.var 64 1)) empty swap 5
    (some ("read of undefined local 1", "read of undefined local"))
  replay out "zero" (one [] (.var 64 0)) empty noArgs 0 budget
  replay out "short" calls empty [[ok]] 4 budget
  replay out "before-trap" calls empty [[bad]] 1 budget
  replay out "explicit" calls empty [[bad]] 2 (some ("explicit trap", "trap"))
  replay out "undefined" (one [] (.var 64 0)) empty noArgs
    (trap := some ("read of undefined local 0", "read of undefined local"))
  let addr := Expr.literal 64 1
  let load := Stmt.load 0 2 .big addr
  replay out "unwritten" (one [.store 1 .little addr (.literal 8 0), load] (.var 64 0)) layout noArgs
    (trap := some ("uninitialized byte at 2", "read of uninitialized byte"))
    (beforeTrap := "event,0,1,0x0000000000000001,1,0x0000000000000000\n")
  let oob (a : Nat) := some (s!"out-of-bounds access at {a} width 2", "address outside its memory region")
  replay out "no-memory" (one [load] (.var 64 0)) empty noArgs (trap := oob 1)
  -- Adjacent regions cannot serve one access. Bounds precede payload evaluation.
  replay out "cross" (one [.store 2 .big (.literal 64 3) (.var 16 0)] (.literal 64 0)) layout noArgs
    (trap := oob 3)

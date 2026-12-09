module

import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Thms

/-! Kernel-checked witnesses for clocked replay of bare-* XADD.

Each `example` below is verified by `rfl`, `decide` or `cbv` — the kernel fully
reduces both sides, so there is no axiom use and no `sorry`.

The witnesses cover:
1. **Clock sensitivity**: different `now` values produce different auto IDs
2. **Compensation**: when `now ≤ last.ms`, the successor rule takes over
3. **Carry**: when the sequence is maxed, successor increments the millisecond
4. **Clock contribution decidability**: `clockContributes` is correctly decidable
5. **Step projection**: `autoStep` matches `Generated.step` at concrete stores
6. **Time insensitivity behind**: equal outputs when both times are behind
7. **Milliseconds projection**: `<ms>-*` is fully time-independent
-/

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

private def key : Key := [0, 255]
private def pair : Bytes × Bytes := ([102], [118])
private def max : UInt64 := ID.maxComponent
private def entry (id : ID) : Entry := ⟨id, pair, []⟩
private def empty : Store := Store.empty
private def at_ (last : ID) : Store := empty.write key (some (.stream ⟨[entry last], last⟩))
private def ok (store : Store) (id : ID) : Response × Store :=
  (.ok id.reply, match store key with
    | some (.stream value) => store.write key (some (.stream (value.append (entry id))))
    | _ => store.write key (some (.stream (Value.empty.append (entry id)))))

/-! ### 1. Clock sensitivity: different `now` values → different auto IDs -/

/-- Fresh clock `now = 1001` with `last = (1000, 5)`: ID is `(1001, 0)`. -/
example : autoID 1001 ⟨1000, 5⟩ = ⟨1001, 0⟩ := rfl

/-- Behind clock `now = 999` with `last = (1000, 5)`: ID is `(1000, 6)` via successor. -/
example : autoID 999 ⟨1000, 5⟩ = ⟨1000, 6⟩ := rfl

/-- Equal clock `now = 1000` with `last = (1000, 5)`: still successor → `(1000, 6)`. -/
example : autoID 1000 ⟨1000, 5⟩ = ⟨1000, 6⟩ := rfl

/-- The two results differ: clock matters when it advances, not when it doesn't. -/
example : autoID 1001 ⟨1000, 5⟩ ≠ autoID 999 ⟨1000, 5⟩ := by decide

/-! ### 2. Compensation: successor rule when behind -/

/-- Clock at 3, stream at `(1000, 5)`: compensation produces `(1000, 6)`. -/
example : autoID 3 ⟨1000, 5⟩ = ⟨1000, 6⟩ := rfl

/-- Clock at 0, stream at `(0, 0)`: 0 is not less than 0, so successor → `(0, 1)`. -/
example : autoID 0 ⟨0, 0⟩ = ⟨0, 1⟩ := rfl

/-- Clock at 0, stream at `(7, 3)`: far behind, compensation → `(7, 4)`. -/
example : autoID 0 ⟨7, 3⟩ = ⟨7, 4⟩ := rfl

/-! ### 3. Carry: maxed sequence increments millisecond -/

/-- Sequence maxed at `(7, max)`: successor carries to `(8, 0)`. -/
example : autoID 3 ⟨7, max⟩ = ⟨8, 0⟩ := rfl

/-- Even with a fresh clock below the last ms, carry still works. -/
example : autoID 5 ⟨7, max⟩ = ⟨8, 0⟩ := rfl

/-- Fresh clock above still wins: `now = 9 > 7 = last.ms`. -/
example : autoID 9 ⟨7, max⟩ = ⟨9, 0⟩ := rfl

/-! ### 4. `clockContributes` decidability witnesses -/

example : clockContributes 1001 ⟨1000, 5⟩ := by decide
example : ¬clockContributes 1000 ⟨1000, 5⟩ := by decide
example : ¬clockContributes 999 ⟨1000, 5⟩ := by decide
example : clockContributes 1 ⟨0, 0⟩ := by decide
example : ¬clockContributes 0 ⟨0, 0⟩ := by decide

/-! ### 5. `autoStep` matches `Generated.step` at concrete stores -/

/-- Fresh key with advancing clock: creates the stream. -/
example : autoStep 1000 empty key pair = ok empty ⟨1000, 0⟩ := rfl

/-- Fresh key with zero clock: compensation from `0-0` gives `(0, 1)`. -/
example : autoStep 0 empty key pair = ok empty ⟨0, 1⟩ := rfl

/-- Existing stream, advancing clock. -/
example : autoStep 1001 (at_ ⟨1000, 5⟩) key pair = ok (at_ ⟨1000, 5⟩) ⟨1001, 0⟩ := rfl

/-- Existing stream, behind clock: compensation. -/
example : autoStep 3 (at_ ⟨1000, 5⟩) key pair = ok (at_ ⟨1000, 5⟩) ⟨1000, 6⟩ := rfl

/-- Carry through the step function. -/
example : autoStep 3 (at_ ⟨7, max⟩) key pair = ok (at_ ⟨7, max⟩) ⟨8, 0⟩ := rfl

/-! ### 6. Time insensitivity: equal results when both times are behind -/

/-- Two different behind-clocks produce the same auto step. -/
example : autoStep 3 (at_ ⟨1000, 5⟩) key pair = autoStep 500 (at_ ⟨1000, 5⟩) key pair := rfl

/-- Zero and non-zero both behind: same result. -/
example : autoStep 0 (at_ ⟨7, 3⟩) key pair = autoStep 5 (at_ ⟨7, 3⟩) key pair := rfl

/-! ### 7. Milliseconds projection: `<ms>-*` time-independent -/

/-- `<ms>-*` with different `now` values: identical results. -/
example : Generated.step 0 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 8) pair) =
    Generated.step 999 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 8) pair) := rfl

/-- Same-ms `<ms>-*` with different `now`: identical. -/
example : Generated.step 0 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 7) pair) =
    Generated.step 100 (at_ ⟨7, 3⟩) (.xadd key (.milliseconds 7) pair) := rfl

/-! ### 8. Trace replay: multi-step deterministic replay -/

/-- A three-command trace with clock regression: replay produces the right final store. -/
example :
    let trace : SnapshotTrace :=
      [(5, .xadd key .auto pair), (5, .xadd key .auto pair), (3, .xadd key .auto pair)]
    (replayTrace empty trace).1.map Silmaril.Servers.State.Op.resp =
      [.ok (⟨5, 0⟩ : ID).reply, .ok (⟨5, 1⟩ : ID).reply, .ok (⟨5, 2⟩ : ID).reply] := rfl

/-- Replay responses projection matches step-by-step replay. -/
example :
    let trace : SnapshotTrace :=
      [(1000, .xadd key .auto pair), (999, .xadd key .auto pair)]
    replayResponses empty trace =
      [.ok (⟨1000, 0⟩ : ID).reply, .ok (⟨1000, 1⟩ : ID).reply] := rfl

/-- Empty trace is identity. -/
example : replayTrace empty ([] : SnapshotTrace) = ([], empty) := rfl

/-- The iff forward: executable replay implies relational specification. -/
example :
    let trace : SnapshotTrace := [(5, .xadd key .auto pair)]
    let (ops, final) := replayTrace empty trace
    TraceResult empty trace ops final := replayTrace_sound empty _

/-! ### 9. Time erasure for clock-insensitive commands -/

/-- `<ms>-*` is clock-insensitive. -/
example : isClockInsensitive (.xadd key (.milliseconds 7) pair) = true := rfl

/-- `*` is clock-sensitive. -/
example : isClockInsensitive (.xadd key .auto pair) = false := rfl

/-- Explicit-ID stream commands are clock-insensitive. -/
example : isClockInsensitive (.explicit (.xlen key)) = true := rfl

/-- Time erasure does not change a `<ms>-*` step result. -/
example :
    Generated.timedStep (at_ ⟨7, 3⟩) (999, .xadd key (.milliseconds 8) pair) =
    Generated.timedStep (at_ ⟨7, 3⟩) (eraseTime (999, .xadd key (.milliseconds 8) pair)) := rfl

/-- Time erasure does not change an explicit command step result. -/
example :
    Generated.timedStep (at_ ⟨7, 3⟩) (42, .explicit (.xlen key)) =
    Generated.timedStep (at_ ⟨7, 3⟩) (eraseTime (42, .explicit (.xlen key))) := rfl

/-- A fully clock-insensitive trace produces the same responses with erased times. -/
example :
    let trace : SnapshotTrace :=
      [(100, .xadd key (.milliseconds 8) pair), (200, .xadd key (.milliseconds 9) pair)]
    let erased := trace.map eraseTime
    replayResponses empty trace = replayResponses empty erased := rfl

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay

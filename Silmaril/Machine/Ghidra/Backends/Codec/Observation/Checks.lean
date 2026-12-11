module

import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Thms
meta import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
meta import Silmaril.Machine.Ghidra.Varint.Codec.Trials
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation

open Varint.Codec

#guard replace? maskBytes (rawMask 23) == some (savedMask 23)
#guard (replace? [0x80, 0x64, 0x24, 0xf6, 0xff] (rawMask 59)).isNone
#guard (replace? maskBytes (savedMask 59)).isNone
#guard (replace? maskBytes { rawMask 59 with size := 4 }).isNone
#guard validate savedCode matches .ok ()
#guard decode savedCode matches .error .profileMismatch

-- Link the independently checked image slice to the Lean byte guard.
#guard maskBytes == [0x80, 0x64, 0x24, 0xf6, 0x7f]
#guard (replace? maskBytes { rawMask 59 with ops := ops59.dropLast }).isNone

meta section

private def r := { initial .helper {} 0 with cf := 1, of_ := 1, sf := 1 }

private def input : State :=
  { base := 54, bytes := #[some 0x80], events := maskEvents true .scratch 54 128 }

-- Every byte, including both zero results, both parities and the high-bit boundary.
private def packet (b : Nat) : Bool := Id.run do
  let before := { input with bytes := #[some b.toUInt8] }
  let .ok (.next 64 r₁ s) := (rawMask 59).step {} r before | return false
  let .ok (.next 64 r₂ t) := (savedMask 59).step {} r before | return false
  let v := b % 128
  let ones := ((List.range 7).filter (fun i => v.testBit i)).length
  let expected := { r with cf := 0, of_ := 0, sf := 0, zf := if v == 0 then 1 else 0,
                           pf := if ones % 2 == 0 then 1 else 0 }
  return r₁ == expected && r₂ == expected && s.bytes == #[some v.toUInt8] &&
    s.events == before.events ++ maskEvents true .scratch 54 b &&
    t == { s with events := before.events ++ maskEvents false .scratch 54 b } && t != s

#guard (List.range 256).all packet
#guard [rawMask 59, savedMask 59].all fun i =>
  (i.step {} r {} matches .error (.uninitialized 54)) &&
  (i.step {} r { input with base := 55 } matches .error (.bounds .load 54 1))

-- Changing the byte between the store and the next load breaks the saved-value argument.
#guard Id.run do
  let .ok t := store {} input 54 1 0 | return false
  let .ok (v, _) := load {} { t with bytes := #[some 1] } 54 | return false
  return v == 1 && flags r v != flags r 0

private def caller : State := { events := input.events }

-- The identical five events at any other marker must all survive.
#guard keep false 5 (input.events ++ input.events) == input.events
#guard keep true 5 (input.events ++ input.events) == maskEvents false .scratch 54 128

-- Identical reads in the incoming log and the later copy must survive.
#guard Id.run do
  let .ok (_, post) := observe .helper (projected .helper {} 0 caller) | return false
  let read := Event.mk .load .scratch 54 1 0
  let kept := #[Event.mk .store .scratch 54 1 128, Event.mk .load .scratch 54 1 128,
    Event.mk .store .scratch 54 1 0, read, Event.mk .store .buffer 16 1 0]
  return post.events == caller.events ++ kept && post.events.toList.count read == 4

private def comparePut (helper : Bool) (x : UInt64) : Bool := Id.run do
  let e := if helper then Entry.helper else Entry.put
  let .ok raw := invoke code e {} x caller | return false
  let some want := projectPut? helper {} x caller raw | return false
  let .ok saved := invoke savedCode e {} x caller | return false
  let .ok corrected := observe e (projected e {} x caller) | return false
  let get := source code .get {} 0 saved.2 budget
  let savedGet := source savedCode .get {} 0 saved.2 budget
  return saved == want && corrected == saved && get.trace == savedGet.trace &&
    (get.result matches .ok _) && masks get.trace == 0 &&
    (projectPut? helper {} x caller (raw.1, { raw.2 with events := raw.2.events.pop })).isNone

#guard [false, true].all fun h =>
  [0, 127, 128, 16383, 16384, 0x00ffffffffffffff, 0x0100000000000000, 0xffffffffffffffff].all (comparePut h)

-- Stop on either side of PC 59, including a later fault with a partial backing array.
#guard Id.run do
  let full := source code .helper {} 0 caller budget
  let i := full.trace.findIdx (fun row => row.1 == 59)
  for fuel in [i, i + 1] do
    let raw := source code .helper {} 0 caller fuel
    let saved := source savedCode .helper {} 0 caller fuel
    unless (raw.result matches .error .exhausted) && (saved.result matches .error .exhausted) &&
      masks raw.trace == fuel - i && ((raw.trace == saved.trace) == (fuel == i)) &&
      (projected .helper {} 0 caller fuel).trace == saved.trace do return false
  let raw := source code .helper {} 0 input budget
  let saved := source savedCode .helper {} 0 input budget
  return (raw.result matches .error (.bounds .store 16 1)) &&
    (saved.result matches .error (.bounds .store 16 1)) && masks raw.trace == 1 &&
    raw.trace != saved.trace && (projected .helper {} 0 input).trace == saved.trace

#guard (projected .put { rsp := 8 } 0 caller 0).result matches .error .badLayout

end

run_cmd do
  for name in [``replace_iff, ``address_eq, ``scratch_region, ``stack_invariant,
      ``store_read, ``pc59_outcome, ``mask_outcomes,
      ``mask_step, ``replace_step, ``raw_ne_saved, ``projected_eq, ``graph_projected, ``projected_invoke,
      ``same_frames, ``fault_iff, ``raw_trace_iff, ``event_gap, ``get_intact] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Backends.Codec.Observation

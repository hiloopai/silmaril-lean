module

import Silmaril.Machine.Ghidra.Varint.Short.Thms
meta import Silmaril.Machine.Ghidra.Varint.Short.Calls
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Varint.Short

open Codec (State Layout Event Kind runPut runGet runHelper invokeChecked invoke validate)

meta section

local instance : BEq (Except Codec.Fault (UInt64 × State)) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- Back just the wide result and the supplied input bytes. The buffer region
-- ends at the address limit. Its unused tail and the scratch area need no backing.
private def high : Layout := { buffer := 2^64 - 9, result := 2^64 - 17 }
private def prior : Event := ⟨.store, .result, high.result, 1, 0xa5⟩

private def seed (bytes : Array (Option UInt8)) : State :=
  { base := high.result, bytes := Array.replicate 8 (some 0xa5) ++ bytes, events := #[prior] }

private def access (kind : Kind) (i : Nat) (byte : UInt8) : Event :=
  ⟨kind, .buffer, high.buffer + i, 1, byte.toNat⟩

private def encoded (digits : List UInt8) : State :=
  let s := seed (digits.map some).toArray
  let writes := digits.mapIdx (access .store)
  { s with events := s.events ++ writes.reverse.toArray }

private def decoded (digits : List UInt8) (x : Nat) : State :=
  let s := encoded digits
  let word := [x.toUInt8, (x / 256).toUInt8] ++ List.replicate 6 0
  let loads := digits.mapIdx (access .load)
  { s with bytes := ((word ++ digits).map some).toArray
           events := (s.events ++ loads.toArray).push ⟨.store, .result, high.result, 8, x⟩ }

private def canonical (x : UInt64) (digits : List UInt8) : Bool :=
  let n := digits.length.toUInt64
  let s := seed (Array.replicate digits.length none)
  runPut x s high == .ok (n, encoded digits) &&
    runGet (encoded digits) high == .ok (n, decoded digits x.toNat)

#guard canonical 0 [0] && canonical 127 [0x7f]
#guard canonical 128 [0x81, 0] && canonical 16383 [0xff, 0x7f]
#guard runGet (encoded [0x80, 0]) high == .ok (2, decoded [0x80, 0] 0)
#guard runGet (encoded [0x80, 0x7f]) high == .ok (2, decoded [0x80, 0x7f] 127)

-- Missing backing, unknown bytes, and an incomplete wide store fail differently.
#guard runPut 127 (seed #[]) high == .error (.bounds .store high.buffer 1)
#guard runPut 128 (seed #[]) high == .error (.bounds .store (high.buffer + 1) 1)
#guard runPut 128 { base := high.buffer + 1, bytes := #[none] } high ==
  .error (.bounds .store high.buffer 1)
#guard runGet (seed #[]) high == .error (.bounds .load high.buffer 1)
#guard runGet (seed #[none]) high == .error (.uninitialized high.buffer)
#guard runGet (seed #[some 0x80]) high == .error (.bounds .load (high.buffer + 1) 1)
#guard runGet (seed #[some 0x80, none]) high == .error (.uninitialized (high.buffer + 1))
#guard runGet { base := high.result + 1, bytes := Array.replicate 8 (some 0) } high ==
  .error (.bounds .store high.result 8)
#guard runPut 0 (seed #[]) { high with buffer := high.buffer + 1 } == .error .badLayout
#guard runGet (seed #[]) { high with result := high.buffer } == .error .badLayout

-- The successful two-byte paths take exactly 12 and 16 instruction markers.
private def blank : State := seed #[none, none]
private def pair : State := encoded [0xff, 0x7f]

#guard invokeChecked Codec.code .put high 16383 blank 12 == .ok (2, pair)
#guard invokeChecked Codec.code .put high 16383 blank 11 == .error .exhausted
#guard invokeChecked Codec.code .get high 0 pair 16 == .ok (2, decoded [0xff, 0x7f] 16383)
#guard invokeChecked Codec.code .get high 0 pair 15 == .error .exhausted

-- The bounds in the short theorems matter. Next comes either a helper
-- scratch access or a third buffer read, both outside the backing array.
#guard runPut 16384 blank high == .error (.bounds .store high.scratch 1)
#guard runPut 16384 blank high != putSpec 16384 blank high
#guard runGet (encoded [0x80, 0x80]) high == .error (.bounds .load (high.buffer + 2) 1)
#guard runGet (encoded [0x80, 0x80]) high != getSpec (encoded [0x80, 0x80]) high

-- Delay the low-digit store until after the high-digit store. This preserves
-- the return and every byte on success but changes the trace and first fault.
private def reordered : List Codec.Instr :=
  Codec.code.map fun i =>
    match i.pc with
    | 226 => { i with ops := Codec.ops230 }
    | 230 => { i with ops := Codec.ops233 }
    | 233 => { i with ops := Codec.ops226 }
    | _ => i

#guard validate reordered matches .ok ()
#guard invokeChecked reordered .put high 16383 blank == .error .profileMismatch
#guard invoke reordered .put high 16383 blank ==
  .ok (2, { pair with events := #[prior, access .store 0 0xff, access .store 1 0x7f] })
#guard invoke reordered .put high 128 (seed #[]) == .error (.bounds .store high.buffer 1)

-- Dropping bit 13 in the decoder changes the wide store but keeps the count.
private def narrowed : List Codec.Instr :=
  Codec.code.map fun i =>
    if i.pc = 555 then
      { i with ops := i.ops.set 2 (.binary .INT_AND .EAX .EAX (.k 4 0x1f80)) }
    else i

#guard validate narrowed matches .ok ()
#guard invokeChecked narrowed .get high 0 pair == .error .profileMismatch
#guard invoke narrowed .get high 0 pair == .ok (2, decoded [0xff, 0x7f] 8191)

-- Direct helper entry on a short word reaches PC 59. After clearing the
-- high bit it reads scratch three times for SF, ZF and PF, then copies out.
#guard match runHelper 134 {} with
  | .ok (n, s) =>
    let rd : Event := ⟨.load, .scratch, 54, 1, 6⟩
    n == 2 && s.events == #[
      ⟨.store, .scratch, 54, 1, 134⟩, ⟨.store, .scratch, 55, 1, 129⟩,
      ⟨.load, .scratch, 54, 1, 134⟩, ⟨.store, .scratch, 54, 1, 6⟩, rd, rd, rd,
      ⟨.load, .scratch, 55, 1, 129⟩, ⟨.store, .buffer, 16, 1, 129⟩,
      rd, ⟨.store, .buffer, 17, 1, 6⟩]
  | _ => false

end

-- A client can start from a successful profile check on a supplied packet list.
example (raw out : List Codec.Instr) (h : Codec.decode raw = .ok out)
    (s : State) (l : Layout) (hs : shortInput s l) :
    Codec.invokeChecked raw .get l 0 s 16 = Codec.Expected.get l s := by
  rw [(Codec.decode_iff.mp h).1, checked_get s l hs 16 (by decide), ← get_eq s l hs]
  exact get_expected s l hs

-- Compose a length call on any word with a successful short roundtrip.
example (w x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (hl : l.valid) (hb : backed s l.buffer (width x).toNat) (hr : backed s l.result 8) :
    ∃ u, Execs [.length w, .put x, .get] s l (.ok ([measured w, measured x, measured x], u)) := by
  obtain ⟨t, u, hp, hs, hg, _⟩ := roundtrip x s l hx hl hb hr
  rw [put_eq x s l hx] at hp
  rw [get_eq t l hs] at hg
  have dom : InDomain [.length w, .put x, .get] s l := by
    simp [InDomain, Call.allowed, callSpec, hx, hp, hs]
  refine ⟨u, (execs_iff _ s l dom _).mpr ?_⟩
  simp [callsSpec, callSpec, hp, hg, bind, Except.bind]
  rfl

end Silmaril.Machine.Ghidra.Varint.Short

open Lean Elab Command

-- Audit the whole theorem header, including future additions.
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `Silmaril.Machine.Ghidra.Varint.Short.Thms do
      continue
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    if (`Silmaril.Machine.Ghidra.Varint.Short).isPrefixOf name then
      logInfo m!"{name} depends on {used}"
      count := count + 1
  if count == 0 then throwError "No short codec declarations audited"

module

import Silmaril.Machine.Ghidra.Varint.Codec.Thms
import Silmaril.Machine.Ghidra.Varint.Codec.Trials
meta import Silmaril.Machine.Ghidra.Varint.Codec.Trials
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Varint.Codec

-- Every bit position, transitions on both sides and non-uniform payloads.
#guard Trials.words.length == 37
#guard Trials.words.all fun x =>
  [false, true].all fun h => (Trials.replay h {} x {}).isOk

#guard (List.range 64).all fun k =>
  let bit := (2^k : Nat).toUInt64
  [bit - 1, bit, bit + 1, ~~~bit].all fun x => (Trials.replay false {} x {}).isOk

#guard Expected.encode (2^56) == [128,192,128,128,128,128,128,128,0]
#guard Expected.encode (2^63) == [192,128,128,128,128,128,128,128,0]
#guard Expected.encode 0xffffffffffffffff == List.replicate 9 255
#guard match Trials.replay false {} (2^63) {} with
  | .ok o => (o.written, o.consumed, o.groups, o.final.events.size) == (9, 9, 10, 19)
  | _ => false

-- Relocate above the signed range. Mix both entry points without clearing
-- old events, initialized bytes, undefined cells or neighbors of each span.
private def high : Nat := 2^64 - 80
private def relocated : Layout := { buffer := high + 71, result := high + 4, rsp := high + 42 }
private def seeded : State :=
  { base := high
    bytes := ((List.range 80).map fun i => if i % 3 == 0 then none else some i.toUInt8).toArray
    events := #[⟨.store, .scratch, high + 33, 1, 33⟩] }

#guard (Trials.words.zipIdx.foldlM (fun s (x, i) =>
  (Trials.replay (i % 2 == 0) relocated x s).map Trials.Observation.final) seeded).isOk

-- Get must work independently of put, including on noncanonical encodings.
private def input (wire : List UInt8) : State :=
  { bytes := Array.replicate 16 none ++ (wire.map some).toArray ++ Array.replicate 40 none }

private def readCheck (wire : List UInt8) (x : UInt64) (n : Nat) : Bool :=
  let s := input wire
  match runGet s, Expected.get {} s with
  | .ok out, .ok want =>
    Expected.decode wire == some (x, n) && out == want && out.1 == n.toUInt64 &&
    out.2.events.size == n + 1 && out.2.events.back? == some ⟨.store, .result, 32, 8, x.toNat⟩
  | _, _ => false

#guard (List.range 9).all fun i =>
  readCheck (List.replicate i 128 ++ [1, 255]) 1 (i + 1)
#guard readCheck [0x80,0x81,0xff,0x7f,0xff] 32767 4
#guard (List.range 256).all fun i =>
  readCheck (List.replicate 8 128 ++ [i.toUInt8, 0x7f]) i.toUInt64 9

-- First-fault checks. The two public stores run in order 1, 0.
private def fails {α : Type} (out : Except Fault α) (expected : Fault) : Bool :=
  match out with
  | .error e => e == expected
  | .ok _ => false

private def putFault (helper : Bool) (x : UInt64) (s : State) (f : Fault) : Bool :=
  fails (if helper then runHelper x s else runPut x s) f && fails (Expected.put helper {} x s) f

private def getFault (s : State) (f : Fault) : Bool :=
  fails (runGet s) f && fails (Expected.get {} s) f

#guard putFault false 42 { bytes := #[] } (.bounds .store 16 1)
#guard putFault false 129 { bytes := Array.replicate 17 none } (.bounds .store 17 1)
#guard putFault false 129 { base := 17 } (.bounds .store 16 1)
#guard (List.range 8).all fun i =>
  putFault true (2^55) { bytes := Array.replicate (54 + i) none } (.bounds .store (54 + i) 1)
#guard putFault false 16384 { base := 17 } (.bounds .store 16 1)
#guard (List.range 9).all fun i =>
  putFault false (2^56) { base := 17 + i } (.bounds .store (16 + i) 1)
#guard (List.range 9).all fun i =>
  let s := input (List.replicate i 128)
  getFault s (.uninitialized (16 + i)) &&
    getFault { s with bytes := s.bytes.extract 0 (16 + i) } (.bounds .load (16 + i) 1)
#guard (List.range 8).all fun i =>
  let s := input [128, 42]
  getFault { s with bytes := s.bytes.extract 0 (32 + i) } (.bounds .store 32 8)
#guard ([{ buffer := 25 }, { result := 54 }, { buffer := 64 },
    { rsp := 9 }, { buffer := 2^64 - 8 }, { rsp := 2^64 - 7 }] : List Layout).all fun l =>
  fails (runPut 0 {} l) .badLayout && fails (runGet {} l) .badLayout

-- Tight public and helper fuel on eight digits. Carry, borrow, oversized
-- shifts, sign extension and aliasing all have concrete regression cases.
#guard fails (invoke code .put {} (2^55) {} 132) .exhausted
#guard fails (invoke code .helper {} (2^55) {} 127) .exhausted
#guard (invoke code .helper {} (2^55) {} 128).isOk
#guard Binary.INT_CARRY.eval 8 (2^64 - 1) 1 == 1
#guard Binary.INT_SCARRY.eval 4 (2^31 - 1) 1 == 1
#guard Binary.INT_SBORROW.eval 4 (2^31) 1 == 1
#guard Binary.INT_LEFT.eval 4 1 32 == 0 && Binary.INT_RIGHT.eval 8 1 (2^64 - 1) == 0
#guard Unary.INT_SEXT.eval 8 1 255 == 2^64 - 1
#guard match (Scratch.mk { initial .get {} 0 with rax := 2^32 + 42 } []).write .EAX 511 with
  | .ok s => s.regs.rax == 2^32 + 511 && (s.read .AL).toOption == some 255
  | _ => false

-- Whole-image checks include edits on paths never taken by the selected call.
private def edit (pc : Nat) (ops : List Op) : List Instr :=
  code.map fun i => if i.pc = pc then { i with ops } else i

#guard code.length == 194 && (code.map (·.ops.length)).sum == 1994
#guard (decode code).toOption == some code
#guard fails (decode (code.drop 1)) .badPC
#guard fails (decode (code ++ code)) .badPC
#guard fails (decode (edit 207 [.BRANCH 1])) .badPC
#guard fails (decode (edit 207 [.BRANCH 272])) .badPC
#guard fails (decode (edit 207 [.BRANCH 0, .BRANCH 0])) .unsupported
#guard fails (decode (edit 272 [.LOAD_RAM .RAX .RDI])) .badWidth
#guard fails (decode (edit 567 [.STORE_RAM .ECX .RAX])) .badWidth
#guard fails (decode (edit 192 [.unary .COPY .CF (.k 1 256)])) .badWidth
#guard fails (decode (edit 192 [.unary .COPY (.k 8 1) .RAX])) .badOperand
#guard fails (decode (edit 192 [.unary .COPY (.u 1 8) .RSI])) .badWidth
#guard fails (decode (edit 196 [.CBRANCH 248 (.u 0x2c300 1)])) .undefinedTemp
#guard fails (decode (edit 190 [.LOAD_RAM .RIP .RDI, .binary .INT_ADD .RSP .RSP (.k 8 8),
  .RETURN .RIP])) .unsupported
#guard fails (invokeChecked (edit 191 [.unary .COPY .RAX .RAX]) .get {} 0 {}) .profileMismatch

-- Well-typed changes rejected at admission. Running them at the lower
-- level distinguishes interpretation of the packets from the expectations.
private def shifted := edit 222 (.binary .INT_AND (.u 0x6e800 4) (.k 4 8) (.k 4 63) :: ops222.drop 1)
private def masked := edit 516 (ops516 ++ [.binary .INT_AND .RDX .RDX (.k 8 127)])
private def missingLoad := edit 59 (ops59.take 6 ++ ops59.drop 7)
private def movedLoad := edit 59 (ops59.toArray.swapIfInBounds 6 7).toList

#guard [shifted, masked, missingLoad, movedLoad].all fun raw =>
  (validate raw).isOk && fails (decode raw) .profileMismatch
#guard match invoke shifted .put {} 129 {} with
  | .ok (2, s) => Trials.bytes? s 16 2 == some [128, 1] && Expected.encode 129 == [129, 1]
  | _ => false
#guard match invoke masked .get {} 0 (input (List.replicate 9 255)) with
  | .ok (9, s) => Trials.bytes? s 32 8 == some (127 :: List.replicate 7 255)
  | _ => false
#guard match invoke missingLoad .put {} 16384 {}, runPut 16384 {} with
  | .ok out, .ok full =>
    out.1 == full.1 && out.2.bytes == full.2.bytes && out.2.events.size + 1 == full.2.events.size &&
    (projectPut? false {} 16384 {} out).isNone
  | _, _ => false

-- The data trace alone cannot tell if a reload moved past the SF
-- computation. Program admission must check the ordered syntax as well.
#guard match invoke movedLoad .put {} 16384 {}, runPut 16384 {} with
  | .ok out, .ok full => out == full
  | _, _ => false

-- The three flag reads are bracketed by the clear (PC 59, op 5)
-- and the reverse-copy load (PC 96, op 0). For a single digit all
-- four loads have identical payloads, addresses and tags.
#guard (ops59.zipIdx.filterMap fun (op, i) => match op with
    | .LOAD_RAM .. => some (i, Kind.load)
    | .STORE_RAM .. => some (i, Kind.store)
    | _ => none) == [(3, .load), (5, .store), (6, .load), (8, .load), (10, .load)]
#guard ops96.head? == some (.LOAD_RAM (.u 0x11e80 1) .RCX)

private def projectionCheck : Bool := Id.run do
  let rd := Event.mk .load .scratch 54 1 42
  let before : State := { events := #[rd] }
  let .ok (n, raw) := runHelper 42 before | return false
  let project := fun events => projectPut? true {} 42 before (n, { raw with events })
  let some (count, s) := project raw.events | return false
  let expected := #[rd, ⟨.store, .scratch, 54, 1, 170⟩, ⟨.load, .scratch, 54, 1, 170⟩,
    ⟨.store, .scratch, 54, 1, 42⟩, rd, ⟨.store, .buffer, 16, 1, 42⟩]
  return count == 1 && raw.events.size == 9 && s.events == expected && s.bytes == raw.bytes &&
    (projectPut? true {} 42 before (2, raw)).isNone &&
    (projectPut? true {} 42 before (n, { raw with bytes := before.bytes })).isNone &&
    (project (raw.events.push rd)).isNone &&
    (project (raw.events.setIfInBounds 4 { rd with tag := .buffer })).isNone &&
    (project (raw.events.setIfInBounds 4 { rd with value := 0 })).isNone &&
    (project (raw.events.swapIfInBounds 3 4)).isNone &&
    (project (raw.events.extract 1 raw.events.size)).isNone

#guard projectionCheck
#guard Trials.words.all fun x => [false, true].all fun h => Id.run do
  let .ok o := Trials.replay h {} x {} | return false
  let some (n, put) := projectPut? h {} x {} (o.written, o.afterPut) | return false
  let .ok (k, final) := runGet put | return false
  let size := if n == 9 || (!h && n ≤ 2) then 2*n.toNat + 1 else 4*n.toNat + 3
  return k == n && final.bytes == o.final.bytes && final.events.size == size &&
    final.events.extract put.events.size final.events.size ==
      o.final.events.extract o.afterPut.events.size o.final.events.size

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``validated, ``decode_code, ``decode_iff, ``invokeChecked_code,
      ``runPut, ``runHelper, ``runGet, ``Trials.replay, ``projectPut?] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Varint.Codec

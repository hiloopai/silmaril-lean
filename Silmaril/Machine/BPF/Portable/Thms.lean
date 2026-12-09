module

public import Silmaril.Machine.BPF.Portable.Defs
import Silmaril.Proofs.Machine.BPF.Portable.Read

/-! # Executing a CO-RE field read before and after relocation -/

public section
namespace Silmaril.Machine.BPF.Portable
open Core.Layouts

/-- Every u32 can be represented at a suitable address in arbitrary background memory. -/
theorem place_field (order : ISA.Endian) (m : Extended.Memory) (addr count : Nat)
    (v : BitVec 32) (below : addr + count ≤ 2^32) (aligned : addr % count = 0) :
    FieldAt order (place order m addr count v) addr count v :=
  Proofs.Machine.BPF.Portable.place_field order m addr count v below aligned

/-- Concrete bytes, including the register nibble order and both offset bytes. -/
theorem wire_image (order : ISA.Endian) (n : Nat) :
    let regs : ISA.Byte := if order == .little then 0x10 else 0x01
    let off := ISA.Wire.split order 8 (.ofNat 16 n)
    original order = [0x61, regs, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0] ∧
    relocated order n = [0x79, regs, off.1, off.2, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0] :=
  Proofs.Machine.BPF.Portable.wire_image order n

/-- Serializing the relocation result gives exactly the widened program. -/
theorem wire_move (order : ISA.Endian) (n : Nat) (hn : n ≤ 32767) :
    move order (destination n 8) = .ok (relocated order n) :=
  Proofs.Machine.BPF.Portable.wire_move order n hn

/-- The decoded load and exit return the represented value with only R0 and PC changed. -/
theorem execute_read {σ : Type} (order : ISA.Endian) (world : Extended.World σ)
    (base n : Nat) (hn : n ≤ 32767) (size : ISA.Size)
    (width : Extended.bytes size = 4 ∨ Extended.bytes size = 8) (v : BitVec 32)
    (field : FieldAt order world.memory (base + n) (Extended.bytes size) v) :
    execute order (ISA.Extended.toBytes order (readExit size (.ofNat 16 n))) world base =
      returned world base v :=
  Proofs.Machine.BPF.Portable.execute_read order world base n hn size width v field

/-- The relocation and both executions succeed. Their exact final states are given
independently, even when the worlds have different shared state types. -/
theorem field_read_commutes {σ τ : Type} (order : ISA.Endian)
    (src : Extended.World σ) (dst : Extended.World τ) (a b n : Nat)
    (hn : n ≤ 32767) (v : BitVec 32)
    (localField : FieldAt order src.memory a 4 v)
    (targetField : FieldAt order dst.memory (b + n) 8 v) :
    move order (destination n 8) = .ok (relocated order n) ∧
    execute order (original order) src a = returned src a v ∧
    execute order (relocated order n) dst b = returned dst b v :=
  Proofs.Machine.BPF.Portable.field_read_commutes order src dst a b n hn v localField targetField

/-- Executing the actual output of relocation yields the original exit observation. -/
theorem observation_agrees {σ τ : Type} (order : ISA.Endian)
    (src : Extended.World σ) (dst : Extended.World τ) (a b n : Nat)
    (hn : n ≤ 32767) (v : BitVec 32)
    (localField : FieldAt order src.memory a 4 v)
    (targetField : FieldAt order dst.memory (b + n) 8 v) :
    (move order (destination n 8)).map (fun bs => (execute order bs dst b).reason?) =
      .ok ((execute order (original order) src a).reason?) :=
  Proofs.Machine.BPF.Portable.observation_agrees order src dst a b n hn v localField targetField

/-- Missing x produces poison. With helpers disabled, decoding rejects before any step. -/
theorem missing_rejected {σ : Type} (order : ISA.Endian) (w : Extended.World σ) (b : Nat) :
    move order noField = .ok (poisonCode order) ∧
    execute order (poisonCode order) w b =
      .stop (.fault (.rejected .encoding)) (Extended.initial w (.ofNat 64 b)) :=
  Proofs.Machine.BPF.Portable.missing_rejected order w b

end Silmaril.Machine.BPF.Portable

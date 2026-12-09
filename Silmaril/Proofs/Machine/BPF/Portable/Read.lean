module

public import Silmaril.Machine.BPF.Portable.Defs
import Silmaril.Machine.BPF.Core.Thms
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Machine.BPF.ISA.Thms
import all Init.Data.List.Control
import all Init.Data.List.SplitOn.Basic

public section
namespace Silmaril.Proofs.Machine.BPF.Portable
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Portable
open Silmaril.Machine.BPF.Extended (Word)

private theorem byte_slice (x : Word) (i j : Nat) (hj : j < 64) :
    ((Extended.byteAt x i).setWidth 64 <<< (8 * i)).getLsbD j =
      (decide (j / 8 = i) && x.getLsbD j) := by
  simp only [Extended.byteAt, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h : j / 8 = i
  · have e : 8 * i + (j - 8 * i) = j := by omega
    simp [h, hj, e, show ¬ j < 8 * i by omega, show j - 8 * i < 8 by omega,
      show j - 8 * i < 64 by omega]
  · by_cases lt : j < 8 * i
    · simp [h, lt]
    · simp [h, show ¬ j - 8 * i < 8 by omega]

private theorem read_field (order : ISA.Endian) (count : Nat)
    (width : count = 4 ∨ count = 8) (v : BitVec 32) (get : Nat → Option ISA.Byte)
    (h : ∀ i < count, get i =
      some (Extended.byteAt (v.setWidth 64) (Extended.lane order count i))) :
    Extended.readWord order count get = some (v.setWidth 64) := by
  rcases width with rfl | rfl
  all_goals
    simp [Extended.readWord, List.range_succ, h]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_or, byte_slice _ _ _ hj]
    by_cases hz : (v.setWidth 64).getLsbD j = false
    · simp [hz]
    have hlt : j < 32 := by
      by_cases hn : j < 32
      · exact hn
      have := BitVec.getLsbD_of_ge v j (by omega)
      simp [BitVec.getLsbD_setWidth, this] at hz
    have hv : (v.setWidth 64).getLsbD j = true := by simpa using hz
    cases order <;> simp [hv, Extended.lane] <;> grind

private theorem addr_exact (b n : Nat) (hn : n ≤ 32767) (hb : b + n ≤ 2^32) :
    (BitVec.ofNat 64 b + (BitVec.ofNat 16 n).signExtend 64).toNat = b + n := by
  rw [BitVec.toNat_add, BitVec.toNat_signExtend]
  have sign : (BitVec.ofNat 16 n).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
    omega
  simp [sign]
  omega

private theorem load_field {σ : Type} (e : ISA.Endian) (w : Extended.World σ)
    (b n : Nat) (hn : n ≤ 32767) (sz : ISA.Size)
    (width : Extended.bytes sz = 4 ∨ Extended.bytes sz = 8) (v : BitVec 32)
    (h : FieldAt e w.memory (b + n) (Extended.bytes sz) v) :
    (Extended.initial w (.ofNat 64 b)).world.memory.load e true sz
        (.ofNat 64 b + (BitVec.ofNat 16 n).signExtend 64) = .ok (v.setWidth 64) := by
  have below := h.below
  have ha := addr_exact b n hn (by omega)
  have cells : ∀ i < Extended.bytes sz,
      ((Extended.initial w (.ofNat 64 b)).world.memory (b + n + i)).byte? =
        some (Extended.byteAt (v.setWidth 64) (Extended.lane e (Extended.bytes sz) i)) := by
    intro i hi
    have lo : ¬ 2^32 ≤ b + n + i := by omega
    simpa only [Extended.initial, Extended.Memory.frame, Extended.Memory.replace,
      Extended.frameBase, Nat.zero_mul, Nat.add_zero, lo, false_and, ↓reduceIte] using h.cells i hi
  have read := read_field e _ width v _ cells
  unfold Extended.Memory.load Extended.checkSpan
  rw [ha, read]
  simp [h.aligned, show ¬ b + n + Extended.bytes sz > 2^64 by omega]
  rfl

theorem execute_read {σ : Type} (order : ISA.Endian) (world : Extended.World σ)
    (base n : Nat) (hn : n ≤ 32767) (size : ISA.Size)
    (width : Extended.bytes size = 4 ∨ Extended.bytes size = 8) (v : BitVec 32)
    (field : FieldAt order world.memory (base + n) (Extended.bytes size) v) :
    execute order (ISA.Extended.toBytes order (readExit size (.ofNat 16 n))) world base =
      returned world base v := by
  let s := Extended.initial world (.ofNat 64 base)
  let prog := readExit size (.ofNat 16 n)
  have ok : prog.all (ISA.Extended.wellFormed .linux618 .disabled) := by rfl
  have loaded := load_field order world base n hn size width v field
  let t := { s with pc := 1, regs := s.regs.put 0 (v.setWidth 64) }
  have step : Extended.step (config order) prog (Extended.noCalls 0) s = .next t := by
    change Extended.coreStep _ (.load size 0 1 (.ofNat 16 n)) s = .next t
    have hl : Extended.execCore (config order) (.load size 0 1 (.ofNat 16 n)) s =
        .ok (.next t) := by
      change ((Extended.initial world (.ofNat 64 base)).world.memory.load order true size
        (.ofNat 64 base + (BitVec.ofNat 16 n).signExtend 64) >>= _) = _
      rw [loaded]
      rfl
    simp only [Extended.coreStep, hl]
  unfold execute
  change Extended.runBytes (config order) _ _ (ISA.Extended.toBytes (config order).host prog)
    Extended.noCalls 2 s = _
  rw [Extended.runBytes_encode ok, Extended.run, step]
  rfl

-- Byte order affects bitfield shifts, but this query is a byte offset.
private theorem offset_order (order : ISA.Endian) (src dst : BTF.Graph) (st : Core.State) :
    Core.relocate src dst { endian := order } st Core.Layouts.offsetRelo =
      Core.relocate src dst {} st Core.Layouts.offsetRelo := by rfl

open Core.Layouts

private theorem moved (order : ISA.Endian) (n : Nat) (hn : n ≤ 32767)
    (tail : List Core.Slot) :
    Core.relocateSection source (destination n 8) { endian := order } metadata [112]
      (load 0 1 :: tail) =
        .ok ⟨⟨0x79, 0, 1, BitVec.ofNat 16 n, 0⟩ :: tail, [(2, [3])]⟩ := by
  have sect : Core.sectionRecords source metadata [112] = .ok [offsetRelo] := by cbv
  have eqn (dst : BTF.Graph) (code : List Core.Slot) :
      Core.relocateSection source dst { endian := order } metadata [112] code =
      Core.relocateSection source dst {} metadata [112] code := by
    unfold Core.relocateSection
    rw [sect]
    change (Core.relocate source dst _ { code } offsetRelo >>= pure) =
      (Core.relocate source dst _ { code } offsetRelo >>= pure)
    rw [offset_order]
  rw [eqn]
  exact Core.moved_load n hn 0 1 tail

theorem wire_move (order : ISA.Endian) (n : Nat) (hn : n ≤ 32767) :
    move order (destination n 8) = .ok (relocated order n) := by
  unfold move relocateBytes original ISA.Extended.toBytes
  rw [ISA.Wire.read_write]
  let code : List Core.Slot := [load 0 1, ⟨0x95, 0, 0, 0, 0⟩]
  have raw : ISA.Extended.encodeProgram (readExit .w 0) = code := rfl
  rw [raw]
  change (Core.relocateSection source _ _ metadata [112]
      ((code.map (ISA.Extended.Raw.pack order)).map (ISA.Extended.Raw.unpack order)) >>= _) = _
  simp only [List.map_map, Function.comp_def, ISA.Extended.Raw.unpack_pack, List.map_id']
  unfold code
  rw [moved order n hn]
  rfl

theorem field_read_commutes {σ τ : Type} (order : ISA.Endian)
    (src : Extended.World σ) (dst : Extended.World τ) (a b n : Nat)
    (hn : n ≤ 32767) (v : BitVec 32)
    (localField : FieldAt order src.memory a 4 v)
    (targetField : FieldAt order dst.memory (b + n) 8 v) :
    move order (destination n 8) = .ok (relocated order n) ∧
    execute order (original order) src a = returned src a v ∧
    execute order (relocated order n) dst b = returned dst b v := by
  refine ⟨wire_move order n hn, ?_, ?_⟩
  · exact execute_read order src a 0 (by decide) .w (.inl rfl) v localField
  · exact execute_read order dst b n hn .dw (.inr rfl) v targetField

theorem observation_agrees {σ τ : Type} (order : ISA.Endian)
    (src : Extended.World σ) (dst : Extended.World τ) (a b n : Nat)
    (hn : n ≤ 32767) (v : BitVec 32)
    (localField : FieldAt order src.memory a 4 v)
    (targetField : FieldAt order dst.memory (b + n) 8 v) :
    (move order (destination n 8)).map (fun bs => (execute order bs dst b).reason?) =
      .ok ((execute order (original order) src a).reason?) := by
  obtain ⟨hm, hl, hr⟩ := field_read_commutes order src dst a b n hn v localField targetField
  rw [hm, hl]
  change Except.ok (execute order (relocated order n) dst b).reason? = _
  rw [hr]
  rfl

theorem missing_rejected {σ : Type} (order : ISA.Endian) (w : Extended.World σ) (b : Nat) :
    move order noField = .ok (poisonCode order) ∧
    execute order (poisonCode order) w b =
      .stop (.fault (.rejected .encoding)) (Extended.initial w (.ofNat 64 b)) := by
  constructor
  · cases order <;> cbv
  · have h : ISA.Extended.fromBytes order .linux618 .disabled (poisonCode order) = none := by
      cases order <;> cbv
    unfold execute Extended.runBytes
    rw [show (config order).host = order from rfl, h]

theorem place_field (order : ISA.Endian) (m : Extended.Memory) (addr count : Nat)
    (v : BitVec 32) (below : addr + count ≤ 2^32) (aligned : addr % count = 0) :
    FieldAt order (place order m addr count v) addr count v := by
  refine ⟨below, aligned, ?_⟩
  intro i hi
  simp [place, Extended.Memory.replace, hi, Extended.Cell.byte?]

theorem wire_image (order : ISA.Endian) (n : Nat) :
    let regs : ISA.Byte := if order == .little then 0x10 else 0x01
    let off := ISA.Wire.split order 8 (.ofNat 16 n)
    original order = [0x61, regs, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0] ∧
    relocated order n = [0x79, regs, off.1, off.2, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0] := by
  unfold relocated
  generalize BitVec.ofNat 16 n = off
  cases order <;> constructor <;> cbv

end Silmaril.Proofs.Machine.BPF.Portable

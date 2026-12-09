module

public import Silmaril.X86.FramedLeaf.Spill.Defs
public import Silmaril.X86.Ext.Store
import Init.Omega

/-! Shared steps of the pinned `-O0` spill proofs: fetching at an offset,
frame addresses, and the byte facts of the swapped loads and stores. The byte
facts restate private lemmas of `Silmaril.Proofs.X86.BufferLeaf.Sound`, which
this topic may not import. -/

public section

namespace Silmaril.Proofs.X86.FramedLeaf.Spill

open Silmaril.X86 (State MState Word Byte encodeWords_singleton)
open Silmaril.X86.Ext
open Silmaril.X86.BufferLeaf (packBE unpackBE swappedArgument)
open Silmaril.Process (Memory)
open Silmaril.Machine.LittleEndian (wordByte encodeWords)

theorem fetch_at {m : MState} {entry : Word} {code : List Byte} {offset len : Nat}
    {i : Instr} (loaded : Loaded m.memory entry code)
    (rip : m.core.rip = entry + BitVec.ofNat 64 offset)
    (fits : offset + len ≤ code.length)
    (decoded : decode ((code.drop offset).take len) = some (i, len)) :
    fetch m.memory m.core.rip.toNat = .decoded i len := by
  have pos := (decode_length decoded).2.1
  rw [rip, loaded.toNat_add (by omega)]
  exact fetch_eq_decoded_iff.mpr ⟨_, loaded.fetchBytes_sub pos fits, decoded⟩

/-- A permission covers each subspan. -/
theorem perm_sub {memory : Memory} {access : Silmaril.Process.Access} {address length : Nat}
    (h : memory.Permitted access address length) {start len : Nat} (pos : 0 < len)
    (lower : address ≤ start) (upper : start + len ≤ address + length) :
    memory.Permitted access start len :=
  Silmaril.X86.Ext.Memory.Permitted.sub h pos lower upper

/-- Subtracting at most the value of a word. -/
theorem toNat_sub_ofNat {r : Word} {k : Nat} (h : k ≤ r.toNat) :
    (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
  have lt := r.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

/-- A frame slot `[rbp - k]` below the saved RBP, as a natural address. -/
theorem slot_addr {r : Word} {d : BitVec 32} {k : Nat}
    (hd : d.signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - k)) (hk : 0 < k) (hk' : k ≤ 2 ^ 32)
    (room : 8 + k ≤ r.toNat) :
    (r - 8#64 + d.signExtend 64).toNat = r.toNat - (8 + k) := by
  have lt := r.isLt
  rw [hd, BitVec.toNat_add, toNat_sub_ofNat (k := 8) (by omega), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - k < 2 ^ 64 by omega)]
  rw [show r.toNat - 8 + (2 ^ 64 - k) = (r.toNat - (8 + k)) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `[rbp + d]` with RBP at the saved-RBP slot, as a natural address. -/
theorem rbp_slot_addr {s : State} {r : Word} {d : BitVec 32} {k : Nat} (next : Word)
    (rbp : s.read .rbp = r - 8#64)
    (hd : d.signExtend 64 = BitVec.ofNat 64 (2 ^ 64 - k)) (hk : 0 < k) (hk' : k ≤ 2 ^ 32)
    (room : 8 + k ≤ r.toNat) :
    ((Mem.ofReg .rbp none d).addr s next).toNat = r.toNat - (8 + k) := by
  simp only [Mem.addr, Mem.ofReg, Base.value_reg, Option.map_none, Option.getD_none,
    BitVec.add_zero, rbp]
  exact slot_addr hd hk hk' room

/-- `[reg]`, as a natural address. -/
theorem reg_addr {s : State} {reg : Silmaril.X86.Reg} {v : Word} (next : Word)
    (h : s.read reg = v) : ((Mem.ofReg reg none 0#32).addr s next).toNat = v.toNat := by
  simp [Mem.addr, Mem.ofReg, h]

/-- A four-byte load of a zero-extended 32-bit value returns it. -/
theorem load32 (v : BitVec 32) :
    ((BitVec.ofNat 64 ((v.setWidth 64).toNat % 2 ^ (8 * 4))).setWidth Sz.d.bits).setWidth 64 =
      v.setWidth 64 := by
  have bound := v.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt bound]

/-- The low half of a zero-extended 32-bit value is the value. -/
theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- A store inside the frame is a step of the frame footprint. -/
theorem writesWithin_frame {rule : Silmaril.X86.FramedLeaf.Spill.Rule} {m : MState}
    {address : Nat} {bytes : List Byte} {before after : Memory}
    (stored : Stored before after address bytes)
    (lower : (m.core.read .rsp).toNat - rule.frameSize ≤ address)
    (upper : address + bytes.length ≤ (m.core.read .rsp).toNat) :
    Memory.WritesWithin before after (Silmaril.X86.FramedLeaf.Spill.InFrame rule m) :=
  stored.writesWithin fun o ho => ⟨by omega, by omega⟩

theorem encodeWords_eq_leBytes (v : Word) : encodeWords [v] = leBytes v 8 := by
  simp [leBytes, List.ofFn_succ, encodeWords_singleton]

theorem leBytes_pack (a b c d : Byte) :
    leBytes ((packBE d c b a).setWidth 64) 4 = [a, b, c, d] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordByte, packBE, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append]
    iterate 8 (rcases i with _ | i; · simp)
    omega

theorem swap_pack (a b c d : Byte) :
    byteSwap32 (packBE d c b a) = packBE a b c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteSwap32, packBE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem swap_value (v : Word) :
    byteSwap32 (v.setWidth 32) =
      packBE (v.extractLsb' 0 8) (v.extractLsb' 8 8) (v.extractLsb' 16 8) (v.extractLsb' 24 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byteSwap32, packBE, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_setWidth]
  iterate 32 (rcases i with _ | i; · simp)
  omega

theorem store_bytes (v : BitVec 32) :
    leBytes ((byteSwap32 v).setWidth 64) 4 = unpackBE v := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, unpackBE, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordByte, byteSwap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    iterate 8 (rcases i with _ | i; · simp)
    omega

end Silmaril.Proofs.X86.FramedLeaf.Spill

module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Thms

public section

/-! # Readback of memory and atomic instructions

The writer's `memarg` (`Binary.memArg`) is read back by `Decode.memArg` when the
alignment is a power of two whose exponent fits below bit 6, the offset fits a `u64`
and the memory index fits a `u32` (`MemArgFits`). On top of that, the single-byte
loads and stores (`plainInstr`'s default branch, which looks the code up in the load,
store, narrow load and narrow store tables in that order) and the `0xFE` atomics
(`atomicInstr`) satisfy `InstrRB`. Table lookups on concrete codes are evaluated by
`simp`; the atomics table is handled through `Atomics.ofOpcode?_opcode?`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-- The bounds under which the writer's `memarg` succeeds and the reader takes it back:
the alignment is a nonzero power of two (the writer fails otherwise, and the reader
returns `2 ^ e`), its exponent is below 64 (bit 6 of the flags announces a memory
index, and flags `≥ 128` are rejected), the offset fits a `u64` and the memory index a
`u32`. -/
@[expose] def MemArgFits (m : MemArg) (mem : Nat) : Prop :=
  m.align ≠ 0 ∧ 2 ^ Nat.log2 m.align = m.align ∧ Nat.log2 m.align < 64 ∧
    m.offset < 2 ^ 64 ∧ mem < 2 ^ 32

/-- `memarg` readback. -/
theorem rb_memArg (m : MemArg) (mem : Nat) (h : MemArgFits m mem) :
    ∃ bs, Emits (Binary.memArg m mem) bs ∧ Reads memArg bs (mem, m) := by
  obtain ⟨h0, hp, ha, ho, hm⟩ := h
  by_cases hz : mem = 0
  · subst hz
    refine ⟨uleb (Nat.log2 m.align) ++ uleb m.offset, ?_, ?_⟩
    · have := emits_seq (emits_u32 "alignment" (show Nat.log2 m.align < 2 ^ 32 by omega))
        (emits_u64 "memory offset" ho)
      simpa [Binary.memArg, h0, hp] using this
    · unfold memArg
      refine reads_pos_bind fun _ => reads_bind (reads_u32 _ (by omega)) ?_
      simp only [show ¬ (Nat.log2 m.align ≥ 128) by omega, show ¬ (Nat.log2 m.align ≥ 64) by omega,
        ↓reduceIte, pure_bind]
      exact reads_bind_nil (reads_u64 _ ho) (reads_pure_eq (by rw [hp]))
  · refine ⟨uleb (Nat.log2 m.align + 64) ++ (uleb mem ++ uleb m.offset), ?_, ?_⟩
    · have := emits_seq (emits_u32 "alignment" (show Nat.log2 m.align + 64 < 2 ^ 32 by omega))
        (emits_seq (emits_u32 "memory index" hm) (emits_u64 "memory offset" ho))
      simpa [Binary.memArg, h0, hp, hz] using this
    · unfold memArg
      refine reads_pos_bind fun _ => reads_bind (reads_u32 _ (by omega)) ?_
      simp only [show ¬ (Nat.log2 m.align + 64 ≥ 128) by omega,
        show (Nat.log2 m.align + 64 ≥ 64) by omega, ↓reduceIte, pure_bind, Nat.add_sub_cancel]
      exact reads_bind (reads_u32 _ hm) (reads_bind_nil (reads_u64 _ ho) (reads_pure_eq (by rw [hp])))

/-- Read a memory instruction's immediates after its code: the opcode tables are evaluated
by `simp`, then the memory argument is read. -/
macro "mem_tac" rm:term : tactic => `(tactic| (
  simp [ofCode, NumType.all, loadSOps, storeSOps, intKinds, narrowWidths, signages,
    Binary.loadCode, Binary.storeCode, Binary.loadSCode, Binary.storeSCode]
  exact readsN_of_reads (reads_map $rm)))

/-- A memory instruction whose single-byte code `n` is total in its type. -/
macro "mem_leaf" n:num em:term:max rm:term:max : tactic => `(tactic|
  exact rb_leaf $n (emits_seq (emits_byte _) $em) (by decide) fun _ => by
    simp only [UInt8.reduceToNat, plainInstr]; mem_tac $rm)

theorem rb_load (mem : Nat) (m : MemArg) (t : NumType) (h : MemArgFits m mem) :
    InstrRB (.load mem m t) := by
  obtain ⟨bs, em, rm⟩ := rb_memArg m mem h
  cases t
  · mem_leaf 0x28 em rm
  · mem_leaf 0x29 em rm
  · mem_leaf 0x2A em rm
  · mem_leaf 0x2B em rm

theorem rb_store (mem : Nat) (m : MemArg) (t : NumType) (h : MemArgFits m mem) :
    InstrRB (.store mem m t) := by
  obtain ⟨bs, em, rm⟩ := rb_memArg m mem h
  cases t
  · mem_leaf 0x36 em rm
  · mem_leaf 0x37 em rm
  · mem_leaf 0x38 em rm
  · mem_leaf 0x39 em rm

/-- A byte taken from a table entry that exists. -/
theorem emits_opt_byte {c : Nat} (w : String) {e : Enc Unit} {bs : List UInt8} (he : Emits e bs) :
    Emits (do Binary.byte (← Binary.opt (some c) w); e) (c.toUInt8 :: bs) := by
  simpa [Binary.opt] using emits_seq (emits_byte c) he

/-- A memory instruction whose single-byte code `n` comes from a partial table. -/
macro "mem_leaf_opt" n:num em:term:max rm:term:max : tactic => `(tactic|
  exact rb_leaf $n (emits_opt_byte (c := $n) _ $em) (by decide) fun _ => by
    simp only [UInt8.reduceToNat, plainInstr]; mem_tac $rm)

theorem rb_loadS (mem : Nat) (m : MemArg) (t : IntKind) (w : NarrowWidth) (s : Signage)
    (h : MemArgFits m mem) (hc : Binary.loadSCode t w s ≠ none) :
    InstrRB (.loadS mem m t w s) := by
  obtain ⟨bs, em, rm⟩ := rb_memArg m mem h
  cases t <;> cases w <;> cases s
  case i32.w8.signed => mem_leaf_opt 0x2C em rm
  case i32.w8.unsigned => mem_leaf_opt 0x2D em rm
  case i32.w16.signed => mem_leaf_opt 0x2E em rm
  case i32.w16.unsigned => mem_leaf_opt 0x2F em rm
  case i64.w8.signed => mem_leaf_opt 0x30 em rm
  case i64.w8.unsigned => mem_leaf_opt 0x31 em rm
  case i64.w16.signed => mem_leaf_opt 0x32 em rm
  case i64.w16.unsigned => mem_leaf_opt 0x33 em rm
  case i64.w32.signed => mem_leaf_opt 0x34 em rm
  case i64.w32.unsigned => mem_leaf_opt 0x35 em rm
  case i32.w32.signed => exact absurd rfl hc
  case i32.w32.unsigned => exact absurd rfl hc

theorem rb_storeS (mem : Nat) (m : MemArg) (t : IntKind) (w : NarrowWidth)
    (h : MemArgFits m mem) (hc : Binary.storeSCode t w ≠ none) :
    InstrRB (.storeS mem m t w) := by
  obtain ⟨bs, em, rm⟩ := rb_memArg m mem h
  cases t <;> cases w
  case i32.w8 => mem_leaf_opt 0x3A em rm
  case i32.w16 => mem_leaf_opt 0x3B em rm
  case i64.w8 => mem_leaf_opt 0x3C em rm
  case i64.w16 => mem_leaf_opt 0x3D em rm
  case i64.w32 => mem_leaf_opt 0x3E em rm
  case i32.w32 => exact absurd rfl hc

theorem rb_atomicFence : InstrRB .atomicFence := by
  refine rb_leaf 0xFE (imm := [0x03, 0x00]) (emits_bytes [0xFE, 0x03, 0x00]) (by decide)
    fun s => readsN_congr (bs := uleb 0x03 ++ [0x00]) ?_ (by rw [uleb_lit (by decide)]; rfl)
  simp only [UInt8.reduceToNat, plainInstr]
  refine readsN_bind (readsN_of_reads (reads_u32 _ (by decide))) ?_
  unfold atomicInstr
  refine readsN_ite_true rfl (readsN_pos_bind fun _ =>
    readsN_bind_nil (readsN_of_reads (reads_readByte _ 0x00)) ?_)
  simp only [UInt8.reduceToNat, ↓reduceIte, pure_bind]
  exact readsN_pure _

/-- Every sub-opcode of the atomics table is a one-byte `u32` other than `atomic.fence`'s. -/
theorem atomics_table_codes : ∀ e ∈ Atomics.table, e.1 < 128 ∧ e.1 ≠ 0x03 := by decide

theorem rb_atomic (mem : Nat) (op : AtomicOp) (m : MemArg) (h : MemArgFits m mem)
    (hc : Atomics.opcode? op ≠ none) : InstrRB (.atomic mem op m) := by
  obtain ⟨bs, em, rm⟩ := rb_memArg m mem h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨e, he, rfl, rfl⟩ : ∃ e ∈ Atomics.table, e.1 = c ∧ e.2 = op := by
    simp only [Atomics.opcode?, Option.map_eq_some_iff] at hc
    obtain ⟨e, he, rfl⟩ := hc
    exact ⟨e, List.mem_of_find?_eq_some he, rfl, by simpa using List.find?_some he⟩
  obtain ⟨hlt, h3⟩ := atomics_table_codes e he
  have hop := (Atomics.ofOpcode?_opcode? e he).1
  refine rb_leaf 0xFE (imm := uleb e.1 ++ bs) ?_ (by decide) fun s => ?_
  · rw [uleb_lit hlt]
    have := emits_seq (emits_byte 0xFE) (emits_opt_byte (c := e.1) (Atomics.name e.2) em)
    simp only [Binary.instr, hc]
    exact this
  · simp only [UInt8.reduceToNat, plainInstr]
    refine readsN_bind (readsN_of_reads (reads_u32 _ (by omega))) ?_
    unfold atomicInstr
    refine readsN_ite_false h3 ?_
    simp only [hop, lookup, pure_bind]
    exact readsN_bind_nil (readsN_of_reads rm) (readsN_pure _)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

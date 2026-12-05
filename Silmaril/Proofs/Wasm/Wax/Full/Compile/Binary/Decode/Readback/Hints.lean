module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Join

public section

/-! # Readback of instructions with a hint table: offsets → `hinted` nodes

The writer records the hint of a `hinted` node at the buffer offset of its inner opcode;
the decoder, at each instruction start, collects the table's hints at that offset and
wraps the instruction in them (`takeHints`). This file proves that decoding the writer's
bytes with the writer's own hint table rebuilds the hinted tree (`exprOf_attachHints`),
and, with `detach_attach`, that the decoded body detaches to the hint-free body and the
hints it started from (`detach_exprOf_attachHints`).

* `ReadsH H p d bs a ms` generalizes `ReadsN` to a cursor carrying the hint table `H`, at
  hint offset `p`; `ms` are the offsets `d` marks as matched.
* `EmitsH e bs E` generalizes `Emits` to a writer that records the hints `E`, at offsets
  relative to where it starts.
* `InstrRBH`/`CoreRB` are the readback laws of an instruction with/without its wrapper.
  The hypothesis of each is that the table, restricted to the instruction's bytes, is
  exactly the writer's entries there: hints elsewhere are never at its instruction starts.
* `HFits.*` is the fragment: `Fits.instr` skeletons with at most one wrapper per
  instruction, which is what `attachHints` produces on a `Fits.instrs` body.

Leaf immediates are read by `plainInstr`, which never touches the hint table, so the leaf
readback is restated with `Reads` (any cursor) rather than `ReadsN`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Leaves read independently of the hint table -/

/-- A leaf instruction: the writer emits an opcode that `instr` hands to `plainInstr`,
and `plainInstr` reads the immediates from any cursor, whatever its hint table. -/
@[expose] def LeafRB (i : BInstr) : Prop :=
  ∃ op imm, Emits (Binary.instr i) (op :: imm) ∧
    (op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F ∧ isTerminator op.toNat = false) ∧
    ∀ s, Reads (plainInstr s op.toNat) imm i

theorem leafRB_of {i : BInstr} (op : UInt8) {imm : List UInt8}
    (he : Emits (Binary.instr i) (op :: imm))
    (hop : op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F ∧ isTerminator op.toNat = false)
    (hr : ∀ s, Reads (plainInstr s op.toNat) imm i) : LeafRB i := ⟨op, imm, he, hop, hr⟩

/-- Chain the reader's immediates: `u32` fields and the final `pure`. -/
macro "reads_tac" : tactic => `(tactic| (
  repeat (first
    | (with_reducible refine reads_bind (reads_u32 _ ?_) ?_; · omega)
    | (with_reducible refine reads_bind_nil (reads_u32 _ ?_) ?_; · omega)
    | (simp only [gcInstr, miscInstr])
    | (with_reducible exact reads_pure _))))

set_option maxHeartbeats 4000000 in
/-- Readback of the leaf instructions of the fragment. -/
theorem leaf_rb (i : BInstr) (hf : Fits.instr i)
    (hs : (∀ l t b, i ≠ .block l t b) ∧ (∀ l t b, i ≠ .loop l t b) ∧ (∀ l t a e, i ≠ .if l t a e)) :
    LeafRB i := by
  cases i
  case unreachable  =>
    exact leafRB_of 0x00 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case nop  =>
    exact leafRB_of 0x01 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case throwRef  =>
    exact leafRB_of 0x0A (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case «return»  =>
    exact leafRB_of 0x0F (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case drop  =>
    exact leafRB_of 0x1A (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refIsNull  =>
    exact leafRB_of 0xD1 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refEq  =>
    exact leafRB_of 0xD3 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refAsNonNull  =>
    exact leafRB_of 0xD4 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i32WrapI64  =>
    exact leafRB_of 0xA7 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case f32DemoteF64  =>
    exact leafRB_of 0xB6 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case f64PromoteF32  =>
    exact leafRB_of 0xBB (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case add128  =>
    exact leafRB_of 0xFC (imm := uleb 0x13) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case sub128  =>
    exact leafRB_of 0xFC (imm := uleb 0x14) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case externConvertAny  =>
    exact leafRB_of 0xFB (imm := uleb 0x1B) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case anyConvertExtern  =>
    exact leafRB_of 0xFB (imm := uleb 0x1A) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refI31  =>
    exact leafRB_of 0xFB (imm := uleb 0x1C) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayLen  =>
    exact leafRB_of 0xFB (imm := uleb 0x0F) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case throw x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x08 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case br x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x0C (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brIf x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x0D (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brOnNull x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xD5 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brOnNonNull x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xD6 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case call x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x10 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case callRef x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x14 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCall x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x12 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCallRef x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x15 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x20 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x21 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localTee x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x22 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case globalGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x23 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case globalSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x24 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x25 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x26 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memorySize x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x3F (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryGrow x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x40 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refFunc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xD2 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case contNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xE0 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case suspend x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xE2 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case callIndirect x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x11 (imm := uleb y ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCallIndirect x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0x13 (imm := uleb y ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case contBind x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xE1 (imm := uleb x ++ uleb y) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case switch x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xE6 (imm := uleb x ++ uleb y) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableSize x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x10 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableGrow x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0F ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x11 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case elemDrop x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0D ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0B ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case dataDrop x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x09 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0E ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableInit x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0C ++ (uleb y ++ uleb x)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x0A ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryInit x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFC (imm := uleb 0x08 ++ (uleb y ++ uleb x)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x00 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDefault x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x01 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x06 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewDefault x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x07 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arraySet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x0E ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x10 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x20 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDefaultDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x21 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refGetDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x22 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structSet x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x05 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewFixed x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x08 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewData x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x09 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewElem x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x0A ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x11 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayInitData x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x12 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayInitElem x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact leafRB_of 0xFB (imm := uleb 0x13 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case select ts =>
    cases ts with
    | none =>
      exact leafRB_of 0x1B (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    | some _ => simp [Fits.instr] at hf
  case mulWide sg =>
    cases sg
    · exact leafRB_of 0xFC (imm := uleb 0x15) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFC (imm := uleb 0x16) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i64ExtendI32 sg =>
    cases sg
    · exact leafRB_of 0xAC (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xAD (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i31Get sg =>
    cases sg
    · exact leafRB_of 0xFB (imm := uleb 0x1D) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFB (imm := uleb 0x1E) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structGet sg x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    rcases sg with _ | _ | _
    · exact leafRB_of 0xFB (imm := uleb 0x02 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFB (imm := uleb 0x03 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFB (imm := uleb 0x04 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayGet sg x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    rcases sg with _ | _ | _
    · exact leafRB_of 0xFB (imm := uleb 0x0B ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFB (imm := uleb 0x0C ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact leafRB_of 0xFB (imm := uleb 0x0D ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case block l t b => exact absurd rfl (hs.1 l t b)
  case loop l t b => exact absurd rfl (hs.2.1 l t b)
  case «if» l t a e => exact absurd rfl (hs.2.2 l t a e)
  case brTable ls d =>
    obtain ⟨hl, hls, hd⟩ : ls.length < 2 ^ 32 ∧ (∀ l ∈ ls, l < 2 ^ 32) ∧ d < 2 ^ 32 := by
      simpa [Fits.instr] using hf
    obtain ⟨bv, ev, rv⟩ := rb_vec (fun l => Binary.u32 l "label") (u32 "label") id ls "label" hl
      fun l h => ⟨_, emits_u32 _ (hls l h), reads_u32 _ (hls l h)⟩
    refine leafRB_of 0x0E (imm := bv ++ uleb d) ?_ (by decide) fun s => ?_
    · have := emits_seq (emits_byte 0x0E) (emits_seq ev (emits_u32 "label" hd))
      simpa [Binary.instr] using this
    · simp only [UInt8.reduceToNat, plainInstr]
      simp only [List.map_id] at rv
      exact reads_bind rv (reads_bind_nil (reads_u32 _ hd) (reads_pure _))
  all_goals simp [Fits.instr] at hf

/-! ## Block types and terminators, from any cursor -/

theorem reads_peekByte_bind {α : Type} {f : Option Nat → Dec α} {b : UInt8} {bs : List UInt8}
    {a : α} (h : Reads (f (some b.toNat)) (b :: bs) a) : Reads (peekByte? >>= f) (b :: bs) a := by
  intro c rest hp hc
  obtain ⟨hlt, hb⟩ := reads_cons_eq (by simpa using hc)
  have := h c rest hp hc
  simpa [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hlt, hb] using this

theorem rb_blockType_any (ty : Option (BlockType Spelling.binary)) (hf : Fits.blockType ty) :
    ∃ bs, Emits (Binary.blockType ty) bs ∧ Reads blockType bs ty := by
  match ty, hf with
  | none, _ =>
    refine ⟨[(0x40 : Nat).toUInt8], emits_byte _, ?_⟩
    unfold blockType
    refine reads_pos_bind fun _ => reads_peekByte_bind ?_
    simp
    exact reads_map (reads_readByte _ _)
  | some (.valType v), hv =>
    obtain ⟨b, bs, e, hb, rd⟩ := rb_valType_after v hv
    refine ⟨b :: bs, by simpa [Binary.blockType] using e, ?_⟩
    unfold blockType
    refine reads_pos_bind fun st => reads_peekByte_bind ?_
    have hb := valTypeByte_range hb
    have h40 : b.toNat ≠ 0x40 := by omega
    simp only
    refine reads_ite_true (by omega) ?_
    exact reads_bind_nil (reads_pos_bind fun s => reads_readByte_bind _ b (rd s)) (reads_pure _)
  | some (.typeUse t), hft =>
    have ht : (t : Nat) < 2 ^ 32 := by simpa [Fits.blockType] using hft
    have hti : ((t : Nat) : Int) < 4294967296 := by exact_mod_cast ht
    obtain ⟨b, bs, eb, hb⟩ := sleb_head t
    refine ⟨b :: bs, ?_, ?_⟩
    · rw [← eb]
      exact emits_sN (bits := 33) (i := (t : Int)) "type index" (by simp) (by simp; omega)
    · unfold blockType
      refine reads_pos_bind fun st => reads_peekByte_bind ?_
      have h40 : b.toNat ≠ 0x40 := by omega
      simp only
      refine reads_ite_false (by omega) ?_
      rw [← eb]
      refine reads_bind_nil (reads_readS 33 _ (by omega) (by omega)
        (sleb_length_le 5 _ (by omega) (by omega) (by omega))) ?_
      simp
      exact reads_pure _

theorem reads_seq_nil (m : Nat) (t : UInt8) (ht : isTerminator t.toNat = true)
    (h18 : t.toNat ≠ 0x18) : Reads (seq (m + 1)) [t] ([], t.toNat) := by
  unfold seq
  refine reads_peekByte_bind ?_
  simp only [ht, ↓reduceIte, h18]
  exact reads_bind_nil (reads_readByte _ t) (reads_pure _)

/-! ## Hint tables -/

/-- Hint entries moved `p` bytes on. -/
@[expose] def shiftH (p : Nat) (E : List (Nat × Hints Nat)) : List (Nat × Hints Nat) :=
  E.map fun e => (p + e.1, e.2)

/-- The entries of a hint table with offsets in `[lo, hi)`. -/
@[expose] def window (H : List (Nat × Hints Nat)) (lo hi : Nat) : List (Nat × Hints Nat) :=
  H.filter fun e => decide (lo ≤ e.1) && decide (e.1 < hi)

/-- The hints at offset `off`, in table order (what `takeHints off` collects). -/
@[expose] def pick (off : Nat) (H : List (Nat × Hints Nat)) : List (Hints Nat) :=
  H.filterMap fun (o, h) => if o = off then some h else none

@[simp] theorem shiftH_nil (p : Nat) : shiftH p [] = [] := rfl

@[simp] theorem shiftH_cons (p : Nat) (e : Nat × Hints Nat) (E : List (Nat × Hints Nat)) :
    shiftH p (e :: E) = (p + e.1, e.2) :: shiftH p E := rfl

@[simp] theorem shiftH_append (p : Nat) (A B : List (Nat × Hints Nat)) :
    shiftH p (A ++ B) = shiftH p A ++ shiftH p B := List.map_append

@[simp] theorem shiftH_shiftH (p q : Nat) (E : List (Nat × Hints Nat)) :
    shiftH p (shiftH q E) = shiftH (p + q) E := by
  simp [shiftH, Function.comp_def, Nat.add_assoc]

@[simp] theorem shiftH_zero (E : List (Nat × Hints Nat)) : shiftH 0 E = E := by simp [shiftH]

theorem mem_shiftH {p : Nat} {E : List (Nat × Hints Nat)} {e : Nat × Hints Nat}
    (h : e ∈ shiftH p E) : ∃ e' ∈ E, e = (p + e'.1, e'.2) := by
  simp only [shiftH, List.mem_map] at h
  obtain ⟨e', he', rfl⟩ := h
  exact ⟨e', he', rfl⟩

theorem window_append (A B : List (Nat × Hints Nat)) (lo hi : Nat) :
    window (A ++ B) lo hi = window A lo hi ++ window B lo hi := List.filter_append ..

theorem window_window (H : List (Nat × Hints Nat)) {lo hi lo' hi' : Nat} (h₁ : lo ≤ lo')
    (h₂ : hi' ≤ hi) : window (window H lo hi) lo' hi' = window H lo' hi' := by
  simp only [window, List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases a : lo' ≤ e.1 <;> by_cases b : e.1 < hi' <;> simp [a, b]; omega

theorem window_sub {H X : List (Nat × Hints Nat)} {lo hi lo' hi' : Nat} (hw : window H lo hi = X)
    (h₁ : lo ≤ lo') (h₂ : hi' ≤ hi) : window H lo' hi' = window X lo' hi' := by
  rw [← hw, window_window H h₁ h₂]

theorem window_in {L : List (Nat × Hints Nat)} {lo hi : Nat}
    (h : ∀ e ∈ L, lo ≤ e.1 ∧ e.1 < hi) : window L lo hi = L := by
  simp only [window]
  rw [List.filter_eq_self]
  intro e he; simpa using h e he

theorem window_out {L : List (Nat × Hints Nat)} {lo hi : Nat}
    (h : ∀ e ∈ L, e.1 < lo ∨ hi ≤ e.1) : window L lo hi = [] := by
  simp only [window]
  rw [List.filter_eq_nil_iff]
  intro e he; have := h e he; simp; omega

/-- A shifted table whose entries lie in `[0, n)` is its own window `[q, q + n)`. -/
theorem window_shiftH_in {E : List (Nat × Hints Nat)} {q n lo hi : Nat}
    (h : ∀ e ∈ E, e.1 < n) (h₁ : lo ≤ q) (h₂ : q + n ≤ hi) : window (shiftH q E) lo hi = shiftH q E :=
  window_in fun e he => by
    obtain ⟨e', he', rfl⟩ := mem_shiftH he; have := h e' he'; simp; omega

theorem window_shiftH_out {E : List (Nat × Hints Nat)} {q n lo hi : Nat}
    (h : ∀ e ∈ E, e.1 < n) (h' : q + n ≤ lo ∨ hi ≤ q) : window (shiftH q E) lo hi = [] :=
  window_out fun e he => by
    obtain ⟨e', he', rfl⟩ := mem_shiftH he; have := h e' he'; simp; omega

theorem pick_window (H : List (Nat × Hints Nat)) {off lo hi : Nat} (h₁ : lo ≤ off)
    (h₂ : off < hi) : pick off (window H lo hi) = pick off H := by
  induction H with
  | nil => rfl
  | cons e H ih =>
    obtain ⟨o, x⟩ := e
    simp only [window, pick, List.filter_cons] at ih ⊢
    by_cases ho : o = off
    · subst ho; simp [h₁, h₂, ih]
    · by_cases hw : lo ≤ o ∧ o < hi
      · simp [hw.1, hw.2, ho, ih]
      · have : (decide (lo ≤ o) && decide (o < hi)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [this, ho, ih]

theorem pick_out {off : Nat} {L : List (Nat × Hints Nat)} (h : ∀ e ∈ L, e.1 ≠ off) :
    pick off L = [] := by
  simp only [pick, List.filterMap_eq_nil_iff]
  intro e he; obtain ⟨o, x⟩ := e; simp [h _ he]

/-! ## Reading with a hint table -/

/-- `d` reads exactly `bs` and returns `a` from the cursors that carry the hint table `H` and
stand at hint offset `p`; it attaches hints at the offsets `ms`, in this order, and leaves
the rest of the cursor unchanged. -/
@[expose] def ReadsH {α : Type} (H : Array (Nat × Hints Nat)) (p : Nat) (d : Dec α)
    (bs : List UInt8) (a : α) (ms : List Nat) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), c.hints = H → c.origin + c.pos = p →
    c.pos ≤ c.bytes.size → c.rest = bs ++ rest →
    d.run c = .ok (a, { c with pos := c.pos + bs.length, matched := c.matched ++ ms.toArray })

theorem readsH_of_reads {α : Type} {d : Dec α} {bs : List UInt8} {a : α}
    (H : Array (Nat × Hints Nat)) (p : Nat) (h : Reads d bs a) : ReadsH H p d bs a [] := by
  intro c rest _ _ hp hc
  simpa using h c rest hp hc

theorem readsH_bind {α β : Type} {H : Array (Nat × Hints Nat)} {p : Nat} {d : Dec α}
    {f : α → Dec β} {b₁ b₂ : List UInt8} {a : α} {r : β} {m₁ m₂ : List Nat}
    (h₁ : ReadsH H p d b₁ a m₁) (h₂ : ReadsH H (p + b₁.length) (f a) b₂ r m₂) :
    ReadsH H p (d >>= f) (b₁ ++ b₂) r (m₁ ++ m₂) := by
  intro c rest hh ho hp hc
  have e₁ := h₁ c (b₂ ++ rest) hh ho hp (by rw [hc, List.append_assoc])
  have hc₂ : ({ c with pos := c.pos + b₁.length, matched := c.matched ++ m₁.toArray } :
      Cursor).rest = b₂ ++ rest := by
    simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.append_assoc, List.drop_left]
  have hp₂ : c.pos + b₁.length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega
  have e₂ := h₂ { c with pos := c.pos + b₁.length, matched := c.matched ++ m₁.toArray } rest hh
    (by simp; omega) hp₂ hc₂
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁ e₂ ⊢
  rw [e₁]; simp only; rw [e₂]
  simp [Nat.add_assoc, Array.append_assoc]

theorem readsH_congr {α : Type} {H : Array (Nat × Hints Nat)} {p : Nat} {d : Dec α}
    {bs bs' : List UInt8} {a : α} {ms ms' : List Nat} (h : ReadsH H p d bs a ms) (e : bs = bs')
    (e' : ms = ms') : ReadsH H p d bs' a ms' := e ▸ e' ▸ h

theorem readsH_pure {α : Type} (H : Array (Nat × Hints Nat)) (p : Nat) (a : α) :
    ReadsH H p (pure a : Dec α) [] a [] :=
  readsH_of_reads H p (reads_pure a)

/-- Enter `instr`: the position, then the hints at it. -/
theorem readsH_takeHints {α : Type} {H : Array (Nat × Hints Nat)} {p : Nat}
    {f : Nat → List (Hints Nat) → Dec α} {bs : List UInt8} {a : α} {ms : List Nat}
    {ws : List (Hints Nat)} (hw : pick p H.toList = ws) (h : ∀ s, ReadsH H p (f s ws) bs a ms) :
    ReadsH H p (pos >>= fun s => get >>= fun c => takeHints (c.origin + s) >>= f s) bs a
      ((if ws = [] then [] else [p]) ++ ms) := by
  intro c rest hh ho hp hc
  have hw' : (c.hints.toList.filterMap fun (o, h) => if o = c.origin + c.pos then some h else none)
      = ws := by rw [hh, ho]; exact hw
  by_cases hn : ws = []
  · have := h c.pos c rest hh ho hp hc
    simp only [hn, ↓reduceIte, List.nil_append]
    simp only [hn] at hw'
    simpa [StateT.run, bind, StateT.bind, pos, get, getThe, MonadStateOf.get, StateT.get,
      takeHints, hw', pure, StateT.pure, Except.bind, Except.pure, hn] using this
  · have := h c.pos { c with matched := c.matched.push p } rest hh ho hp hc
    simp only [hn, ↓reduceIte]
    have hne : (List.filterMap (fun (o, h) => if o = c.origin + c.pos then some h else none)
        c.hints.toList).isEmpty = false := by rw [hw']; simpa using hn
    simp only [StateT.run, bind, StateT.bind, pos, get, getThe, MonadStateOf.get, StateT.get,
      takeHints, pure, StateT.pure, Except.bind, Except.pure, set, hne] at this ⊢
    simp only [hw', ← ho, Bool.false_eq_true, ↓reduceIte] at this ⊢
    simp only [StateT.bind, StateT.set, StateT.pure, Except.pure, pure, bind, Except.bind]
    rw [this]; simp

theorem readsH_bindAt {α β : Type} {H : Array (Nat × Hints Nat)} {p q : Nat} {d : Dec α}
    {f : α → Dec β} {b₁ b₂ : List UInt8} {a : α} {r : β} {m₁ m₂ : List Nat}
    (h₁ : ReadsH H p d b₁ a m₁) (h₂ : ReadsH H q (f a) b₂ r m₂) (hq : q = p + b₁.length) :
    ReadsH H p (d >>= f) (b₁ ++ b₂) r (m₁ ++ m₂) :=
  readsH_bind h₁ (hq ▸ h₂)

theorem readsH_at {α : Type} {H : Array (Nat × Hints Nat)} {p q : Nat} {d : Dec α}
    {bs : List UInt8} {a : α} {ms : List Nat} (h : ReadsH H q d bs a ms) (hq : q = p) :
    ReadsH H p d bs a ms := hq ▸ h

theorem readsH_peek_bind {α : Type} {H : Array (Nat × Hints Nat)} {p : Nat}
    {f : Option Nat → Dec α} {b : UInt8} {bs : List UInt8} {a : α} {ms : List Nat}
    (h : ReadsH H p (f (some b.toNat)) (b :: bs) a ms) :
    ReadsH H p (peekByte? >>= f) (b :: bs) a ms := by
  intro c rest hh ho hp hc
  obtain ⟨hlt, hb⟩ := reads_cons_eq (by simpa using hc)
  have := h c rest hh ho hp hc
  simpa [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hlt, hb] using this

theorem readsH_ite_true {α : Type} {H : Array (Nat × Hints Nat)} {p : Nat} {c : Prop}
    [Decidable c] {d e : Dec α} {bs : List UInt8} {a : α} {ms : List Nat}
    (hc : c) (h : ReadsH H p d bs a ms) : ReadsH H p (if c then d else e) bs a ms := by
  simp only [hc, ↓reduceIte]; exact h

theorem readsH_body {H : Array (Nat × Hints Nat)} {p k : Nat} {bs : List UInt8}
    {l : List BInstr} {ms : List Nat} (w : String) (h : ReadsH H p (seq k) bs (l, 0x0B) ms) :
    ReadsH H p (body (k + 1) w) bs l ms := by
  unfold body
  exact readsH_congr (readsH_bind h (readsH_ite_true rfl (readsH_pure _ _ _))) (by simp)
    (by simp)

/-! ## The writer's hint table -/

/-- `e` appends exactly `bs` and records the hints `E`, at offsets relative to where it
starts writing. -/
@[expose] def EmitsH (e : Enc Unit) (bs : List UInt8) (E : List (Nat × Hints Nat)) : Prop :=
  ∀ s : Out, e.run s =
    .ok ((), (⟨s.bytes ++ bs.toArray, s.hints ++ (shiftH s.bytes.size E).toArray⟩ : Out))

theorem emitsH_of_emits {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) : EmitsH e bs [] := by
  intro s; simpa using h s

theorem emitsH_seq {e₁ e₂ : Enc Unit} {b₁ b₂ : List UInt8} {E₁ E₂ : List (Nat × Hints Nat)}
    (h₁ : EmitsH e₁ b₁ E₁) (h₂ : EmitsH e₂ b₂ E₂) :
    EmitsH (e₁ >>= fun _ => e₂) (b₁ ++ b₂) (E₁ ++ shiftH b₁.length E₂) := by
  intro s
  have e₁' := h₁ s
  have e₂' := h₂ ⟨s.bytes ++ b₁.toArray, s.hints ++ (shiftH s.bytes.size E₁).toArray⟩
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁' e₂' ⊢
  rw [e₁']; simp only; rw [e₂']; simp [Array.append_assoc]

theorem emitsH_hinted (h : Hints Nat) {j : BInstr} {bs : List UInt8} {E : List (Nat × Hints Nat)}
    (hj : EmitsH (Binary.instr j) bs E) : EmitsH (Binary.instr (.hinted h j)) bs ((0, h) :: E) := by
  intro s
  have := hj { s with hints := s.hints.push (s.bytes.size, h) }
  simp only [StateT.run] at this ⊢
  simp only [Binary.instr, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.bind, Except.pure]
  rw [this]; simp

/-! ## Readback judgements with hints -/

/-- The optional `hinted` wrapper of an instruction. -/
@[expose] def wrapOpt (w : Option (Hints Nat)) (j : BInstr) : BInstr := w.toList.foldr .hinted j

/-- The writer's entry for the optional wrapper, at the instruction's start. -/
@[expose] def entryOpt (w : Option (Hints Nat)) : List (Nat × Hints Nat) :=
  w.toList.map fun h => (0, h)

/-- Instruction readback with a hint table: the writer emits a non-empty byte string that
starts with a non-terminator, and records the hints `E` at offsets within it. From any
cursor at hint offset `p` whose table has, within the instruction's bytes, exactly the
entries `E` (moved to `p`), `instr` reads the instruction back, wrappers included, and
marks the offsets of `E` as matched. -/
@[expose] def InstrRBH (i : BInstr) : Prop :=
  ∃ b bs E, EmitsH (Binary.instr i) (b :: bs) E ∧ isTerminator b.toNat = false ∧
    (∀ e ∈ E, e.1 < bs.length + 1) ∧
    ∀ fuel, 3 * (bs.length + 1) < fuel → ∀ (H : Array (Nat × Hints Nat)) (p : Nat),
      window H.toList p (p + (bs.length + 1)) = shiftH p E →
      ReadsH H p (instr fuel) (b :: bs) i (E.map fun e => p + e.1)

/-- Readback of an unwrapped instruction `j`, under an optional wrapper `w` whose hint the
table holds at the instruction's start. The hints `E` of `j`'s own bytes lie after its
start. -/
@[expose] def CoreRB (j : BInstr) : Prop :=
  ∃ b bs E, EmitsH (Binary.instr j) (b :: bs) E ∧ isTerminator b.toNat = false ∧
    (∀ e ∈ E, 0 < e.1 ∧ e.1 < bs.length + 1) ∧
    ∀ fuel, 3 * (bs.length + 1) < fuel → ∀ (w : Option (Hints Nat))
      (H : Array (Nat × Hints Nat)) (p : Nat),
      window H.toList p (p + (bs.length + 1)) = shiftH p (entryOpt w ++ E) →
      ReadsH H p (instr fuel) (b :: bs) (wrapOpt w j) ((entryOpt w ++ E).map fun e => p + e.1)

theorem pick_entry {H : Array (Nat × Hints Nat)} {p n : Nat} {w : Option (Hints Nat)}
    {E : List (Nat × Hints Nat)} (hE : ∀ e ∈ E, 0 < e.1) (hn : 0 < n)
    (hw : window H.toList p (p + n) = shiftH p (entryOpt w ++ E)) : pick p H.toList = w.toList := by
  rw [← pick_window H.toList (Nat.le_refl p) (by omega : p < p + n), hw]
  have hout : pick p (shiftH p E) = [] := pick_out fun e he => by
    obtain ⟨e', he', rfl⟩ := mem_shiftH he; have := hE e' he'; simp; omega
  cases w with
  | none => simpa [entryOpt] using hout
  | some h =>
    simp only [entryOpt, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, shiftH_cons, Nat.add_zero]
    simp only [pick, List.filterMap_cons, ↓reduceIte] at hout ⊢
    rw [hout]

theorem ms_entry (w : Option (Hints Nat)) (p : Nat) (M : List Nat) :
    (if w.toList = [] then [] else [p]) ++ M = (entryOpt w).map (fun e => p + e.1) ++ M := by
  cases w <;> simp [entryOpt]

theorem instrRBH_of_core {j : BInstr} (h : CoreRB j) : InstrRBH j := by
  obtain ⟨b, bs, E, e, hb, hE, rd⟩ := h
  refine ⟨b, bs, E, e, hb, fun x hx => (hE x hx).2, fun fuel hf H p hw => ?_⟩
  simpa [wrapOpt, entryOpt] using rd fuel hf none H p (by simpa [entryOpt] using hw)

theorem instrRBH_hinted {j : BInstr} (h : Hints Nat) (hj : CoreRB j) :
    InstrRBH (.hinted h j) := by
  obtain ⟨b, bs, E, e, hb, hE, rd⟩ := hj
  refine ⟨b, bs, (0, h) :: E, emitsH_hinted h e, hb, ?_, fun fuel hf H p hw => ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact (hE x hx).2
  · simpa [wrapOpt, entryOpt] using rd fuel hf (some h) H p (by simpa [entryOpt] using hw)

/-! ## Leaves -/

theorem coreRB_leaf {j : BInstr} (h : LeafRB j) : CoreRB j := by
  obtain ⟨op, imm, he, ⟨h2, h3, h4, h6, h1f, ht⟩, hr⟩ := h
  refine ⟨op, imm, [], emitsH_of_emits he, ht, by simp, fun fuel hf w H p hw => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have hpk := pick_entry (E := []) (by simp) (by omega) hw
  unfold instr
  refine readsH_congr (readsH_takeHints (ms := []) hpk fun s => ?_) rfl (by simpa using ms_entry w p [])
  refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ op)) ?_) rfl rfl
  split
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact readsH_of_reads _ _ (reads_bind_nil (hr s) (reads_pure _))

/-! ## Sequences -/

/-- Instruction sequences with hints, followed by a terminator other than `delegate`. -/
theorem rbh_seq (l : List BInstr) (h : ∀ i ∈ l, InstrRBH i) (t : UInt8)
    (ht : isTerminator t.toNat = true) (h18 : t.toNat ≠ 0x18) :
    ∃ bs E, EmitsH (Binary.instrs l) bs E ∧ (∀ e ∈ E, e.1 < bs.length) ∧
      ∀ fuel, 3 * (bs.length + 1) < fuel → ∀ (H : Array (Nat × Hints Nat)) (p : Nat),
        window H.toList p (p + bs.length) = shiftH p E →
        ReadsH H p (seq fuel) (bs ++ [t]) (l, t.toNat) (E.map fun e => p + e.1) := by
  induction l with
  | nil =>
    refine ⟨[], [], emitsH_of_emits (by simpa [Binary.instrs] using emits_pure), by simp,
      fun fuel hf H p _ => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simpa using readsH_of_reads H p (reads_seq_nil k t ht h18)
  | cons i is ih =>
    obtain ⟨b, bs, E₁, e, hb, hE₁, rd⟩ := h i List.mem_cons_self
    obtain ⟨bs', E₂, e', hE₂, rd'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨b :: bs ++ bs', E₁ ++ shiftH (bs.length + 1) E₂, ?_, ?_, fun fuel hf H p hw => ?_⟩
    · simpa [Binary.instrs] using emitsH_seq e e'
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hE₁ x hx; simp; omega
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hE₂ y hy; simp; omega
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.length_append, List.length_cons] at hf hw
      have hw₁ : window H.toList p (p + (bs.length + 1)) = shiftH p E₁ := by
        rw [← window_window H.toList (Nat.le_refl p)
          (show p + (bs.length + 1) ≤ p + (bs.length + 1 + bs'.length) by omega), hw]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_in hE₁ (Nat.le_refl _) (Nat.le_refl _),
          window_shiftH_out hE₂ (Or.inr (by omega)), List.append_nil]
      have hw₂ : window H.toList (p + (bs.length + 1)) (p + (bs.length + 1) + bs'.length) =
          shiftH (p + (bs.length + 1)) E₂ := by
        rw [← window_window H.toList (show p ≤ p + (bs.length + 1) by omega)
          (show p + (bs.length + 1) + bs'.length ≤ p + (bs.length + 1 + bs'.length) by omega), hw]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_out hE₁ (Or.inl (by omega)),
          window_shiftH_in hE₂ (Nat.le_refl _) (Nat.le_refl _), List.nil_append]
      unfold seq
      refine readsH_peek_bind ?_
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine readsH_congr (readsH_bindAt (rd k (by omega) H p hw₁)
        (readsH_bindAt (rd' k (by omega) H _ hw₂) (readsH_pure H _ _) rfl) (by simp)) (by simp)
        (by simp [shiftH, Nat.add_assoc])

/-! ## Structured instructions -/

theorem coreRB_block (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, InstrRBH i) : CoreRB (.block () ty b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType_any ty hty
  obtain ⟨bb, E, eb, hE, rb⟩ := rbh_seq b hb 0x0B rfl (by decide)
  refine ⟨0x02, bt ++ (bb ++ [0x0B]), shiftH (1 + bt.length) E, ?_, rfl, ?_,
    fun fuel hf w H p hw => ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x02)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))))
    simpa [Binary.instr] using this
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hE y hy; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
    have hpk := pick_entry (E := shiftH (1 + bt.length) E)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; simp; omega) (by omega) hw
    have hwb : window H.toList (p + 1 + bt.length) (p + 1 + bt.length + bb.length) =
        shiftH (p + 1 + bt.length) E := by
      rw [← window_window H.toList (show p ≤ p + 1 + bt.length by omega)
        (show p + 1 + bt.length + bb.length ≤ p + (bt.length + (bb.length + 0 + 1) + 1) by omega),
        hw]
      simp only [shiftH_append, shiftH_shiftH, window_append]
      rw [window_shiftH_out (n := 1) (fun x hx => by cases w <;> simp_all [entryOpt])
        (Or.inl (by omega)), window_shiftH_in hE (by omega) (by omega)]
      simp [Nat.add_assoc]
    unfold instr
    refine readsH_congr (readsH_takeHints (ms := (shiftH (1 + bt.length) E).map fun e => p + e.1)
      hpk fun s => ?_) rfl (by rw [ms_entry, List.map_append])
    refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x02)) ?_) rfl
      (List.nil_append _)
    simp only [UInt8.reduceToNat]
    refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt
      (readsH_body "end" (rb j (by omega) H (p + 1 + bt.length) hwb))
      (readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl) rfl)
      (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc])

theorem coreRB_loop (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, InstrRBH i) : CoreRB (.loop () ty b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType_any ty hty
  obtain ⟨bb, E, eb, hE, rb⟩ := rbh_seq b hb 0x0B rfl (by decide)
  refine ⟨0x03, bt ++ (bb ++ [0x0B]), shiftH (1 + bt.length) E, ?_, rfl, ?_,
    fun fuel hf w H p hw => ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x03)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))))
    simpa [Binary.instr] using this
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hE y hy; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
    have hpk := pick_entry (E := shiftH (1 + bt.length) E)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; simp; omega) (by omega) hw
    have hwb : window H.toList (p + 1 + bt.length) (p + 1 + bt.length + bb.length) =
        shiftH (p + 1 + bt.length) E := by
      rw [← window_window H.toList (show p ≤ p + 1 + bt.length by omega)
        (show p + 1 + bt.length + bb.length ≤ p + (bt.length + (bb.length + 0 + 1) + 1) by omega),
        hw]
      simp only [shiftH_append, shiftH_shiftH, window_append]
      rw [window_shiftH_out (n := 1) (fun x hx => by cases w <;> simp_all [entryOpt])
        (Or.inl (by omega)), window_shiftH_in hE (by omega) (by omega)]
      simp [Nat.add_assoc]
    unfold instr
    refine readsH_congr (readsH_takeHints (ms := (shiftH (1 + bt.length) E).map fun e => p + e.1)
      hpk fun s => ?_) rfl (by rw [ms_entry, List.map_append])
    refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x03)) ?_) rfl
      (List.nil_append _)
    simp only [UInt8.reduceToNat]
    refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt
      (readsH_body "end" (rb j (by omega) H (p + 1 + bt.length) hwb))
      (readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl) rfl)
      (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc])

theorem entryOpt_lt (w : Option (Hints Nat)) : ∀ e ∈ entryOpt w, e.1 < 1 := by
  intro x hx; cases w <;> simp_all [entryOpt]

theorem coreRB_if (ty : Option (BlockType Spelling.binary)) (t e : List BInstr)
    (hty : Fits.blockType ty) (ht : ∀ i ∈ t, InstrRBH i) (he : ∀ i ∈ e, InstrRBH i) :
    CoreRB (.if () ty t e) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType_any ty hty
  cases e with
  | nil =>
    obtain ⟨tb, Et, etb, hEt, rtb⟩ := rbh_seq t ht 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ (tb ++ [0x0B]), shiftH (1 + bt.length) Et, ?_, rfl, ?_,
      fun fuel hf w H p hw => ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x04)) (emitsH_seq (emitsH_of_emits et)
        (emitsH_seq etb (emitsH_of_emits (emits_byte 0x0B))))
      simpa [Binary.instr] using this
    · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hEt y hy; simp; omega
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
      have hpk := pick_entry (E := shiftH (1 + bt.length) Et)
        (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; simp; omega) (by omega) hw
      have hwt : window H.toList (p + 1 + bt.length) (p + 1 + bt.length + tb.length) =
          shiftH (p + 1 + bt.length) Et := by
        rw [← window_window H.toList (show p ≤ p + 1 + bt.length by omega)
          (show p + 1 + bt.length + tb.length ≤ p + (bt.length + (tb.length + 0 + 1) + 1) by
            omega), hw]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
          window_shiftH_in hEt (by omega) (by omega)]
        simp [Nat.add_assoc]
      unfold instr
      refine readsH_congr (readsH_takeHints
        (ms := (shiftH (1 + bt.length) Et).map fun e => p + e.1) hpk fun s => ?_) rfl
        (by rw [ms_entry, List.map_append])
      refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x04)) ?_) rfl
        (List.nil_append _)
      simp only [UInt8.reduceToNat]
      refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt (b₂ := [])
        (m₂ := []) (rtb k (by omega) H (p + 1 + bt.length) hwt) ?_ rfl)
        (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc])
      simp only [UInt8.reduceToNat, Nat.reduceEqDiff, ↓reduceIte]
      exact readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl
  | cons x xs =>
    obtain ⟨tb, Et, etb, hEt, rtb⟩ := rbh_seq t ht 0x05 rfl (by decide)
    obtain ⟨eb, Ee, eeb, hEe, reb⟩ := rbh_seq (x :: xs) he 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ ((tb ++ [0x05]) ++ (eb ++ [0x0B])),
      shiftH (1 + bt.length) Et ++ shiftH (1 + (bt.length + (tb.length + 1))) Ee, ?_, rfl, ?_,
      fun fuel hf w H p hw => ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x04)) (emitsH_seq (emitsH_of_emits et)
        (emitsH_seq etb (emitsH_seq (emitsH_seq (emitsH_of_emits (emits_byte 0x05)) eeb)
          (emitsH_of_emits (emits_byte 0x0B)))))
      simpa [Binary.instr] using this
    · intro z hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hEt y hy; simp; omega
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hEe y hy; simp; omega
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
      have hpk := pick_entry (E := shiftH (1 + bt.length) Et ++
          shiftH (1 + (bt.length + (tb.length + 1))) Ee)
        (fun z hz => by
          simp only [List.mem_append] at hz
          rcases hz with hz | hz <;> (obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; simp; omega))
        (by omega) hw
      have hwt : window H.toList (p + 1 + bt.length) (p + 1 + bt.length + tb.length) =
          shiftH (p + 1 + bt.length) Et := by
        rw [window_sub hw (by omega) (by omega)]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
          window_shiftH_in hEt (by omega) (by omega), window_shiftH_out hEe (Or.inr (by omega))]
        simp [Nat.add_assoc]
      have hwe : window H.toList (p + 1 + bt.length + (tb.length + 1))
          (p + 1 + bt.length + (tb.length + 1) + eb.length) =
          shiftH (p + 1 + bt.length + (tb.length + 1)) Ee := by
        rw [window_sub hw (by omega) (by omega)]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
          window_shiftH_out hEt (Or.inl (by omega)), window_shiftH_in hEe (by omega) (by omega)]
        simp [Nat.add_assoc]
      unfold instr
      refine readsH_congr (readsH_takeHints
        (ms := (shiftH (1 + bt.length) Et ++ shiftH (1 + (bt.length + (tb.length + 1))) Ee).map
          fun e => p + e.1) hpk fun s => ?_) rfl
        (by rw [ms_entry]; simp only [List.map_append])
      refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x04)) ?_) rfl
        (List.nil_append _)
      simp only [UInt8.reduceToNat]
      refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt
        (b₂ := eb ++ [0x0B]) (m₂ := Ee.map fun e => p + 1 + bt.length + (tb.length + 1) + e.1)
        (rtb (j + 1) (by omega) H (p + 1 + bt.length) hwt) ?_ rfl)
        (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc, Function.comp_def])
      simp only [UInt8.reduceToNat, ↓reduceIte]
      exact readsH_congr (readsH_bindAt
        (readsH_body "end" (readsH_at (reb j (by omega) H (p + 1 + bt.length + (tb.length + 1))
          hwe) (by simp)))
        (readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl) rfl) (by simp) (by simp)

/-! ## The hinted fragment -/

mutual
/-- The hinted fragment: the `Fits.instr` skeleton, in which every instruction carries at
most one `hinted` wrapper (the shape that `Target.attachHints` gives a `Fits.instrs` body). -/
inductive HFits.instr : BInstr → Prop
  | wrap (h : Hints Nat) {j : BInstr} : HFits.core j → HFits.instr (.hinted h j)
  | bare {j : BInstr} : HFits.core j → HFits.instr j
/-- An instruction of the hinted fragment without its wrapper. -/
inductive HFits.core : BInstr → Prop
  | leaf {i : BInstr} : Fits.instr i → (∀ l t b, i ≠ .block l t b) →
      (∀ l t b, i ≠ .loop l t b) → (∀ l t a e, i ≠ .if l t a e) → HFits.core i
  | block {ty : Option (BlockType Spelling.binary)} {b : List BInstr} :
      Fits.blockType ty → HFits.instrs b → HFits.core (.block () ty b)
  | loop {ty : Option (BlockType Spelling.binary)} {b : List BInstr} :
      Fits.blockType ty → HFits.instrs b → HFits.core (.loop () ty b)
  | if {ty : Option (BlockType Spelling.binary)} {t e : List BInstr} :
      Fits.blockType ty → HFits.instrs t → HFits.instrs e → HFits.core (.if () ty t e)
/-- Sequences of the hinted fragment. -/
inductive HFits.instrs : List BInstr → Prop
  | nil : HFits.instrs []
  | cons {i : BInstr} {is : List BInstr} : HFits.instr i → HFits.instrs is →
      HFits.instrs (i :: is)
end

mutual
/-- Instruction readback with hints on the hinted fragment. -/
theorem rbh_instr : ∀ {i : BInstr}, HFits.instr i → InstrRBH i
  | _, .wrap h hj => instrRBH_hinted h (rbh_core hj)
  | _, .bare hj => instrRBH_of_core (rbh_core hj)
theorem rbh_core : ∀ {j : BInstr}, HFits.core j → CoreRB j
  | _, .leaf hf h₁ h₂ h₃ => coreRB_leaf (leaf_rb _ hf ⟨h₁, h₂, h₃⟩)
  | _, .block hty hb => coreRB_block _ _ hty (rbh_instrs hb)
  | _, .loop hty hb => coreRB_loop _ _ hty (rbh_instrs hb)
  | _, .if hty ht he => coreRB_if _ _ _ hty (rbh_instrs ht) (rbh_instrs he)
theorem rbh_instrs : ∀ {l : List BInstr}, HFits.instrs l → ∀ i ∈ l, InstrRBH i
  | _, .nil => by simp
  | _, .cons hi hl => fun j hj =>
      match List.mem_cons.mp hj with
      | .inl h => h ▸ rbh_instr hi
      | .inr h => rbh_instrs hl j h
end

/-! ## Expressions -/

/-- An expression of the hinted fragment: the writer's bytes and hint table are read back by
`expr`, which matches the offset of every hint. -/
theorem rbh_expr (e : List BInstr) (hf : HFits.instrs e) :
    ∃ bs E, EmitsH (Binary.expr e) bs E ∧ (∀ x ∈ E, x.1 < bs.length) ∧
      ∀ (H : Array (Nat × Hints Nat)) (p : Nat), window H.toList p (p + bs.length) = shiftH p E →
        ReadsH H p expr bs e (E.map fun x => p + x.1) := by
  obtain ⟨b, E, eb, hE, rb⟩ := rbh_seq e (rbh_instrs hf) 0x0B rfl (by decide)
  refine ⟨b ++ [0x0B], E, by simpa [Binary.expr] using emitsH_seq eb (emitsH_of_emits
    (emits_byte 0x0B)), fun x hx => by have := hE x hx; simp; omega, fun H p hw => ?_⟩
  have hw' : window H.toList p (p + b.length) = shiftH p E := by
    rw [window_sub hw (Nat.le_refl _) (by simp), window_shiftH_in hE (Nat.le_refl _)
      (Nat.le_refl _)]
  intro c rest hh ho hp hc
  have hlen : (b ++ [0x0B]).length ≤ c.bytes.size - c.pos := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp; omega
  have hk : 3 * (b.length + 1) < 4 * (c.bytes.size - c.pos) + 4 - 1 := by simp at hlen; omega
  obtain ⟨k, hk'⟩ : ∃ k, 4 * (c.bytes.size - c.pos) + 4 = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hb := readsH_body "end" (rb k (by omega) H p hw') c rest hh ho hp hc
  simpa [expr, fuel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hk'] using hb

theorem forIn_list_ok {L : List (Nat × Hints Nat)} {c : Cursor}
    (f : (Nat × Hints Nat) → PUnit → Dec (ForInStep PUnit))
    (hf : ∀ x ∈ L, (f x PUnit.unit).run c = .ok (.yield PUnit.unit, c)) :
    forIn L PUnit.unit f c = .ok (PUnit.unit, c) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hf a List.mem_cons_self
    have ih' := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [StateT.run] at ha ih'
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, ha]
    exact ih'

/-- `checkHints` passes when every hint offset was matched. -/
theorem checkHints_ok (c : Cursor) (h : ∀ x ∈ c.hints.toList, x.1 ∈ c.matched.toList) :
    checkHints.run c = .ok ((), c) := by
  unfold checkHints
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, Except.pure]
  rw [← Array.forIn_toList]
  rw [forIn_list_ok _ ?_]
  · rfl
  · intro x hx
    obtain ⟨o, hh⟩ := x
    have hm : o ∈ c.matched := Array.mem_def.mpr (h _ hx)
    simp [StateT.run, hm, StateT.pure, pure, Except.pure]

/-- An expression of the hinted fragment decodes from its writer bytes with the writer's own
hint table: `exprOf` rebuilds every `hinted` node and leaves no hint unmatched. -/
theorem exprOf_expr_hints (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ o.hints = .ok e := by
  obtain ⟨bs, E, eb, hE, rb⟩ := rbh_expr e hf
  have ho := eb {}
  rw [h] at ho
  cases ho
  simp only [List.size_toArray, List.length_nil, shiftH_zero,
    Array.empty_append] at *
  have hw : window E 0 (0 + bs.length) = shiftH 0 E := by
    rw [shiftH_zero, Nat.zero_add]; exact window_in fun x hx => ⟨Nat.zero_le _, hE x hx⟩
  have hrd := rb E.toArray 0 (by simpa using hw)
    { bytes := ⟨bs.toArray⟩, hints := E.toArray } [] rfl (by simp) (by simp) (by simp [Cursor.rest])
  have hck := checkHints_ok (Cursor.mk ⟨bs.toArray⟩ bs.length 0 E.toArray
    (E.map fun x => x.1).toArray) (fun x hx => List.mem_map.mpr ⟨x, hx, rfl⟩)
  simp only [StateT.run] at hrd hck
  simp [exprOf, run, StateT.run, bind, StateT.bind, Except.bind, hrd, pure, StateT.pure,
    Except.pure, ByteArray.size]
  rw [hck]; simp

/-! ## The shape `attachHints` produces -/

theorem hfits_wrap (hs : List (Nat × Hints Nat)) (n : Nat) {j : BInstr} (h : HFits.core j) :
    HFits.instr (match hintAt hs n with | some h => .hinted h j | none => j) := by
  split
  · exact .wrap _ h
  · exact .bare h

mutual
theorem hfits_attach_instr (hs : List (Nat × Hints Nat)) :
    ∀ (i : BInstr) (n : Nat), Fits.instr i → HFits.instr (attachInstr hs i n).1
  | .block _ ty b, n, hf => by
      obtain ⟨hty, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      simp only [attachInstr]
      exact hfits_wrap hs n (.block hty (hfits_attach_list hs b (n + 1) hb))
  | .loop _ ty b, n, hf => by
      obtain ⟨hty, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      simp only [attachInstr]
      exact hfits_wrap hs n (.loop hty (hfits_attach_list hs b (n + 1) hb))
  | .if _ ty t e, n, hf => by
      obtain ⟨hty, ht, he⟩ : Fits.blockType ty ∧ Fits.instrs t ∧ Fits.instrs e := hf
      simp only [attachInstr]
      exact hfits_wrap hs n (.if hty (hfits_attach_list hs t (n + 1) ht)
        (hfits_attach_list hs e _ he))
  | .tryTable .., _, hf | .try .., _, hf | .hinted .., _, hf => by simp [Fits.instr] at hf
  | .unreachable, n, hf | .nop, n, hf | .throw _, n, hf | .throwRef, n, hf | .contNew _, n, hf
  | .contBind _ _, n, hf | .suspend _, n, hf | .resume _ _, n, hf | .resumeThrow _ _ _, n, hf
  | .resumeThrowRef _ _, n, hf | .switch _ _, n, hf | .br _, n, hf | .brIf _, n, hf
  | .brTable _ _, n, hf | .brOnNull _, n, hf | .brOnNonNull _, n, hf | .brOnCast _ _ _, n, hf
  | .brOnCastFail _ _ _, n, hf | .brOnCastDescEq _ _ _, n, hf | .brOnCastDescEqFail _ _ _, n, hf
  | .return, n, hf | .call _, n, hf | .callRef _, n, hf | .callIndirect _ _, n, hf
  | .returnCall _, n, hf | .returnCallRef _, n, hf | .returnCallIndirect _ _, n, hf | .drop, n, hf
  | .select _, n, hf | .localGet _, n, hf | .localSet _, n, hf | .localTee _, n, hf
  | .globalGet _, n, hf | .globalSet _, n, hf | .load _ _ _, n, hf | .loadS _ _ _ _ _, n, hf
  | .store _ _ _, n, hf | .storeS _ _ _ _, n, hf | .atomic _ _ _, n, hf | .atomicFence, n, hf
  | .memorySize _, n, hf | .memoryGrow _, n, hf | .memoryFill _, n, hf | .memoryCopy _ _, n, hf
  | .memoryInit _ _, n, hf | .dataDrop _, n, hf | .tableGet _, n, hf | .tableSet _, n, hf
  | .tableSize _, n, hf | .tableGrow _, n, hf | .tableFill _, n, hf | .tableCopy _ _, n, hf
  | .tableInit _ _, n, hf | .elemDrop _, n, hf | .refNull _, n, hf | .refFunc _, n, hf
  | .refIsNull, n, hf | .refAsNonNull, n, hf | .refEq, n, hf | .refTest _, n, hf | .refCast _, n, hf
  | .refCastDescEq _, n, hf | .refGetDesc _, n, hf | .structNew _, n, hf
  | .structNewDefault _, n, hf | .structNewDesc _, n, hf | .structNewDefaultDesc _, n, hf
  | .structGet _ _ _, n, hf | .structSet _ _, n, hf | .arrayNew _, n, hf | .arrayNewDefault _, n, hf
  | .arrayNewFixed _ _, n, hf | .arrayNewData _ _, n, hf | .arrayNewElem _ _, n, hf
  | .arrayGet _ _, n, hf | .arraySet _, n, hf | .arrayLen, n, hf | .arrayFill _, n, hf
  | .arrayCopy _ _, n, hf | .arrayInitData _ _, n, hf | .arrayInitElem _ _, n, hf | .refI31, n, hf
  | .i31Get _, n, hf | .const _, n, hf | .binOp _, n, hf | .unOp _, n, hf | .add128, n, hf
  | .sub128, n, hf | .mulWide _, n, hf | .vecConst _, n, hf | .vecUnOp _, n, hf
  | .vecBinOp _, n, hf | .vecTest _, n, hf | .vecShift _, n, hf | .vecBitmask _, n, hf
  | .vecTernOp _, n, hf | .vecBitselect, n, hf | .vecLoad _ _ _, n, hf | .vecStore _ _, n, hf
  | .vecLoadLane _ _ _ _, n, hf | .vecStoreLane _ _ _ _, n, hf | .vecLoadSplat _ _ _, n, hf
  | .vecExtract _ _ _, n, hf | .vecReplace _ _, n, hf | .vecSplat _, n, hf | .vecShuffle _, n, hf
  | .i32WrapI64, n, hf | .i64ExtendI32 _, n, hf | .f32DemoteF64, n, hf | .f64PromoteF32, n, hf
  | .externConvertAny, n, hf | .anyConvertExtern, n, hf =>
      by
        simp only [attachInstr]
        exact hfits_wrap hs n (.leaf hf (by simp) (by simp) (by simp))
theorem hfits_attach_list (hs : List (Nat × Hints Nat)) :
    ∀ (l : List BInstr) (n : Nat), Fits.instrs l → HFits.instrs (attachList hs l n).1
  | [], _, _ => by simp only [attachList]; exact .nil
  | i :: is, n, hf => by
      have hf' : Fits.instr i ∧ Fits.instrs is := hf
      simp only [attachList]
      exact .cons (hfits_attach_instr hs i n hf'.1) (hfits_attach_list hs is _ hf'.2)
end

/-- `attachHints` on a `Fits.instrs` body gives a body of the hinted fragment. -/
theorem hfits_attachHints {hs : List (Nat × Hints Nat)} {b b' : List BInstr}
    (hb : Fits.instrs b) (h : attachHints hs b = .ok b') : HFits.instrs b' := by
  unfold attachHints at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact hfits_attach_list hs b 0 hb

mutual
theorem fits_hintFree_instr : ∀ (i : BInstr), Fits.instr i → HintFree.instr i = true
  | .block _ ty b, hf => by
      obtain ⟨_, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      simp only [HintFree.instr]; exact fits_hintFree_list b hb
  | .loop _ ty b, hf => by
      obtain ⟨_, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      simp only [HintFree.instr]; exact fits_hintFree_list b hb
  | .if _ ty t e, hf => by
      obtain ⟨_, ht, he⟩ : Fits.blockType ty ∧ Fits.instrs t ∧ Fits.instrs e := hf
      simp only [HintFree.instr, fits_hintFree_list t ht, fits_hintFree_list e he, Bool.and_self]
  | .tryTable .., hf | .try .., hf | .hinted .., hf => by simp [Fits.instr] at hf
  | .unreachable, hf | .nop, hf | .throw _, hf | .throwRef, hf | .contNew _, hf
  | .contBind _ _, hf | .suspend _, hf | .resume _ _, hf | .resumeThrow _ _ _, hf
  | .resumeThrowRef _ _, hf | .switch _ _, hf | .br _, hf | .brIf _, hf
  | .brTable _ _, hf | .brOnNull _, hf | .brOnNonNull _, hf | .brOnCast _ _ _, hf
  | .brOnCastFail _ _ _, hf | .brOnCastDescEq _ _ _, hf | .brOnCastDescEqFail _ _ _, hf
  | .return, hf | .call _, hf | .callRef _, hf | .callIndirect _ _, hf
  | .returnCall _, hf | .returnCallRef _, hf | .returnCallIndirect _ _, hf | .drop, hf
  | .select _, hf | .localGet _, hf | .localSet _, hf | .localTee _, hf
  | .globalGet _, hf | .globalSet _, hf | .load _ _ _, hf | .loadS _ _ _ _ _, hf
  | .store _ _ _, hf | .storeS _ _ _ _, hf | .atomic _ _ _, hf | .atomicFence, hf
  | .memorySize _, hf | .memoryGrow _, hf | .memoryFill _, hf | .memoryCopy _ _, hf
  | .memoryInit _ _, hf | .dataDrop _, hf | .tableGet _, hf | .tableSet _, hf
  | .tableSize _, hf | .tableGrow _, hf | .tableFill _, hf | .tableCopy _ _, hf
  | .tableInit _ _, hf | .elemDrop _, hf | .refNull _, hf | .refFunc _, hf
  | .refIsNull, hf | .refAsNonNull, hf | .refEq, hf | .refTest _, hf | .refCast _, hf
  | .refCastDescEq _, hf | .refGetDesc _, hf | .structNew _, hf
  | .structNewDefault _, hf | .structNewDesc _, hf | .structNewDefaultDesc _, hf
  | .structGet _ _ _, hf | .structSet _ _, hf | .arrayNew _, hf | .arrayNewDefault _, hf
  | .arrayNewFixed _ _, hf | .arrayNewData _ _, hf | .arrayNewElem _ _, hf
  | .arrayGet _ _, hf | .arraySet _, hf | .arrayLen, hf | .arrayFill _, hf
  | .arrayCopy _ _, hf | .arrayInitData _ _, hf | .arrayInitElem _ _, hf | .refI31, hf
  | .i31Get _, hf | .const _, hf | .binOp _, hf | .unOp _, hf | .add128, hf
  | .sub128, hf | .mulWide _, hf | .vecConst _, hf | .vecUnOp _, hf
  | .vecBinOp _, hf | .vecTest _, hf | .vecShift _, hf | .vecBitmask _, hf
  | .vecTernOp _, hf | .vecBitselect, hf | .vecLoad _ _ _, hf | .vecStore _ _, hf
  | .vecLoadLane _ _ _ _, hf | .vecStoreLane _ _ _ _, hf | .vecLoadSplat _ _ _, hf
  | .vecExtract _ _ _, hf | .vecReplace _ _, hf | .vecSplat _, hf | .vecShuffle _, hf
  | .i32WrapI64, hf | .i64ExtendI32 _, hf | .f32DemoteF64, hf | .f64PromoteF32, hf
  | .externConvertAny, hf | .anyConvertExtern, hf =>
      by simp [HintFree.instr]
theorem fits_hintFree_list : ∀ (l : List BInstr), Fits.instrs l → HintFree.list l = true
  | [], _ => rfl
  | i :: is, hf => by
      have hf' : Fits.instr i ∧ Fits.instrs is := hf
      simp only [HintFree.list, fits_hintFree_instr i hf'.1, fits_hintFree_list is hf'.2,
        Bool.and_self]
end

/-! ## Offset → hint-node recovery -/

/-- **Offset → hint-node recovery.** Attach hints to a body of the fragment by ordinal and
write the hinted body: decoding the writer's bytes with the writer's own hint table rebuilds
the hinted body. -/
theorem exprOf_attachHints {hs : List (Nat × Hints Nat)} {b b' : List BInstr}
    (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ o.hints = .ok b' :=
  exprOf_expr_hints b' (hfits_attachHints hb h) ho

/-- The full round trip of the hint join: with hints sorted by ordinal, the decoded body
detaches to the hint-free body and the hints it started from. -/
theorem detach_exprOf_attachHints {hs : List (Nat × Hints Nat)} (hs_s : HintsSorted hs)
    {b b' : List BInstr} (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) :
    ∃ d, exprOf ⟨o.bytes⟩ o.hints = .ok d ∧ detachHints d = (b, hs) :=
  ⟨b', exprOf_attachHints hb h ho, detach_attach hs_s (fits_hintFree_list b hb) h⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

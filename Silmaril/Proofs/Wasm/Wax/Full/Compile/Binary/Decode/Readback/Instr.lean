module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

public section

/-! # Readback of instructions (decoding without a hint table) -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

theorem readsN_of_reads {α : Type} {d : Dec α} {bs : List UInt8} {a : α} (h : Reads d bs a) :
    ReadsN d bs a := fun c rest _ hp hc => h c rest hp hc

theorem readsN_pure {α : Type} (a : α) : ReadsN (pure a : Dec α) [] a :=
  readsN_of_reads (reads_pure a)

theorem readsN_bind {α β : Type} {d : Dec α} {f : α → Dec β} {b₁ b₂ : List UInt8} {a : α} {r : β}
    (h₁ : ReadsN d b₁ a) (h₂ : ReadsN (f a) b₂ r) : ReadsN (d >>= f) (b₁ ++ b₂) r := by
  intro c rest hh hp hc
  have e₁ := h₁ c (b₂ ++ rest) hh hp (by rw [hc, List.append_assoc])
  have hc₂ : ({ c with pos := c.pos + b₁.length } : Cursor).rest = b₂ ++ rest := by
    simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.append_assoc, List.drop_left]
  have hp₂ : c.pos + b₁.length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega
  have e₂ := h₂ { c with pos := c.pos + b₁.length } rest hh hp₂ hc₂
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁ e₂ ⊢
  rw [e₁]; simp only; rw [e₂]
  simp [Nat.add_assoc]

theorem readsN_bind_nil {α β : Type} {d : Dec α} {f : α → Dec β} {bs : List UInt8} {a : α} {r : β}
    (h₁ : ReadsN d bs a) (h₂ : ReadsN (f a) [] r) : ReadsN (d >>= f) bs r := by
  simpa using readsN_bind h₁ h₂

theorem readsN_congr {α : Type} {d : Dec α} {bs bs' : List UInt8} {a : α}
    (h : ReadsN d bs a) (e : bs = bs') : ReadsN d bs' a := e ▸ h

theorem readsN_pos_bind {α : Type} {f : Nat → Dec α} {bs : List UInt8} {a : α}
    (h : ∀ p, ReadsN (f p) bs a) : ReadsN (pos >>= f) bs a := by
  intro c rest hh hp hc
  have := h c.pos c rest hh hp hc
  simpa [StateT.run, bind, StateT.bind, pos, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

theorem readsN_get_bind {α : Type} {f : Cursor → Dec α} {bs : List UInt8} {a : α}
    (h : ∀ c, ReadsN (f c) bs a) : ReadsN (get >>= f) bs a := by
  intro c rest hh hp hc
  have := h c c rest hh hp hc
  simpa [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

theorem readsN_takeHints_bind {α : Type} (off : Nat) {f : List (Hints Nat) → Dec α}
    {bs : List UInt8} {a : α} (h : ReadsN (f []) bs a) : ReadsN (takeHints off >>= f) bs a := by
  intro c rest hh hp hc
  have := h c rest hh hp hc
  simpa [takeHints, hh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

/-- An instruction read through `plainInstr`. -/
theorem readsN_instr_plain (fuel : Nat) (op : UInt8) {bs : List UInt8} {i : BInstr}
    (hop : op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F)
    (h : ∀ s, ReadsN (plainInstr s op.toNat) bs i) : ReadsN (instr (fuel + 1)) (op :: bs) i := by
  unfold instr
  refine readsN_pos_bind fun s => readsN_get_bind fun c => readsN_takeHints_bind _ ?_
  refine readsN_bind (readsN_of_reads (reads_readByte _ op)) ?_
  obtain ⟨h2, h3, h4, h6, h1f⟩ := hop
  split
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact readsN_bind_nil (h s) (by simpa using readsN_pure i)

/-- What the instruction readback law says of one instruction: the writer emits a
non-empty byte string that starts with a non-terminator, and `instr` reads it back with
any fuel above three times its length. -/
@[expose] def InstrRB (i : BInstr) : Prop :=
  ∃ b bs, Emits (Binary.instr i) (b :: bs) ∧ isTerminator b.toNat = false ∧
    ∀ fuel, 3 * (b :: bs).length < fuel → ReadsN (instr fuel) (b :: bs) i

/-- A leaf instruction: the writer emits an opcode that `instr` hands to `plainInstr`,
and `plainInstr` reads the immediates back from any cursor, whatever its hint table.
Every non-structured instruction of `Fits.instr` satisfies this (`rb_leaf_fits`); the
hint-free law `InstrRB` and the law with a hint table (`Readback.Hints`) both follow. -/
@[expose] def LeafRB (i : BInstr) : Prop :=
  ∃ op imm, Emits (Binary.instr i) (op :: imm) ∧
    (op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F ∧ isTerminator op.toNat = false) ∧
    ∀ s, Reads (plainInstr s op.toNat) imm i

theorem rb_leaf {i : BInstr} (op : UInt8) {imm : List UInt8} (he : Emits (Binary.instr i) (op :: imm))
    (hop : op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F ∧ isTerminator op.toNat = false)
    (hr : ∀ s, Reads (plainInstr s op.toNat) imm i) : LeafRB i := ⟨op, imm, he, hop, hr⟩

theorem LeafRB.instrRB {i : BInstr} (h : LeafRB i) : InstrRB i := by
  obtain ⟨op, imm, he, ⟨h2, h3, h4, h6, h1f, ht⟩, hr⟩ := h
  refine ⟨op, imm, he, ht, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  exact readsN_instr_plain k op ⟨h2, h3, h4, h6, h1f⟩ fun s => readsN_of_reads (hr s)

theorem uleb_lit {n : Nat} (h : n < 128) : uleb n = [n.toUInt8] := uleb_small h




/-- Prove an `Emits` goal for a concrete writer by running it symbolically. -/
macro "emits_tac" : tactic => `(tactic| (
  intro st
  try simp only [Nat.reducePow] at *
  simp [Binary.instr, Binary.byte, Binary.bytes, Binary.u32, Binary.u32?, StateT.run, bind,
    StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    Except.bind, Except.pure, uleb_lit, *]))

/-- Chain the reader's immediates: `u32` fields and the final `pure`. -/
macro "reads_tac" : tactic => `(tactic| (
  repeat (first
    | (with_reducible refine reads_bind (reads_u32 _ ?_) ?_; · omega)
    | (with_reducible refine reads_bind_nil (reads_u32 _ ?_) ?_; · omega)
    | (simp only [gcInstr, miscInstr])
    | (with_reducible exact reads_pure _))))

/-- The leaf instructions handled in this file: no immediates, index immediates, or a
label table. -/
@[expose] def basicLeaf : BInstr → Bool
  | .unreachable | .nop | .return | .drop | .throwRef | .refIsNull | .refAsNonNull | .refEq
  | .arrayLen | .refI31 | .add128 | .sub128 | .i32WrapI64 | .f32DemoteF64 | .f64PromoteF32
  | .externConvertAny | .anyConvertExtern | .select none | .mulWide _ | .i64ExtendI32 _
  | .i31Get _ | .throw _ | .br _ | .brIf _ | .brOnNull _ | .brOnNonNull _ | .call _ | .callRef _
  | .returnCall _ | .returnCallRef _ | .localGet _ | .localSet _ | .localTee _ | .globalGet _
  | .globalSet _ | .tableGet _ | .tableSet _ | .memorySize _ | .memoryGrow _ | .refFunc _
  | .contNew _ | .suspend _ | .structNew _ | .structNewDefault _ | .arrayNew _
  | .arrayNewDefault _ | .arraySet _ | .arrayFill _ | .refGetDesc _ | .structNewDesc _
  | .structNewDefaultDesc _ | .dataDrop _ | .elemDrop _ | .tableSize _ | .tableGrow _
  | .tableFill _ | .memoryFill _ | .arrayGet _ _ | .callIndirect _ _ | .returnCallIndirect _ _
  | .contBind _ _ | .switch _ _ | .tableCopy _ _ | .tableInit _ _ | .memoryCopy _ _
  | .memoryInit _ _ | .structGet _ _ _ | .structSet _ _ | .arrayNewFixed _ _ | .arrayNewData _ _
  | .arrayNewElem _ _ | .arrayCopy _ _ | .arrayInitData _ _ | .arrayInitElem _ _
  | .brTable _ _ => true
  | _ => false

set_option maxHeartbeats 4000000 in
/-- Readback of the basic leaf instructions. -/
theorem rb_instr_leaf (i : BInstr) (hf : Fits.instr i) (hbasic : basicLeaf i = true) :
    LeafRB i := by
  cases i
  case unreachable  =>
    exact rb_leaf 0x00 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case nop  =>
    exact rb_leaf 0x01 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case throwRef  =>
    exact rb_leaf 0x0A (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case «return»  =>
    exact rb_leaf 0x0F (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case drop  =>
    exact rb_leaf 0x1A (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refIsNull  =>
    exact rb_leaf 0xD1 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refEq  =>
    exact rb_leaf 0xD3 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refAsNonNull  =>
    exact rb_leaf 0xD4 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i32WrapI64  =>
    exact rb_leaf 0xA7 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case f32DemoteF64  =>
    exact rb_leaf 0xB6 (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case f64PromoteF32  =>
    exact rb_leaf 0xBB (imm := []) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case add128  =>
    exact rb_leaf 0xFC (imm := uleb 0x13) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case sub128  =>
    exact rb_leaf 0xFC (imm := uleb 0x14) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case externConvertAny  =>
    exact rb_leaf 0xFB (imm := uleb 0x1B) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case anyConvertExtern  =>
    exact rb_leaf 0xFB (imm := uleb 0x1A) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refI31  =>
    exact rb_leaf 0xFB (imm := uleb 0x1C) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayLen  =>
    exact rb_leaf 0xFB (imm := uleb 0x0F) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case throw x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x08 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case br x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x0C (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brIf x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x0D (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brOnNull x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xD5 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brOnNonNull x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xD6 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case call x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x10 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case callRef x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x14 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCall x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x12 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCallRef x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x15 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x20 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x21 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case localTee x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x22 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case globalGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x23 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case globalSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x24 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableGet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x25 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableSet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x26 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memorySize x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x3F (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryGrow x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x40 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refFunc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xD2 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case contNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xE0 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case suspend x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xE2 (imm := uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case callIndirect x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x11 (imm := uleb y ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case returnCallIndirect x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0x13 (imm := uleb y ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case contBind x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xE1 (imm := uleb x ++ uleb y) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case switch x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xE6 (imm := uleb x ++ uleb y) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableSize x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x10 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableGrow x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0F ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x11 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case elemDrop x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0D ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0B ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case dataDrop x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x09 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0E ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case tableInit x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0C ++ (uleb y ++ uleb x)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x0A ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case memoryInit x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFC (imm := uleb 0x08 ++ (uleb y ++ uleb x)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x00 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDefault x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x01 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNew x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x06 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewDefault x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x07 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arraySet x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x0E ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayFill x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x10 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x20 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structNewDefaultDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x21 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case refGetDesc x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x22 ++ uleb x) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structSet x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x05 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewFixed x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x08 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewData x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x09 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayNewElem x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x0A ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayCopy x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x11 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayInitData x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x12 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayInitElem x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    exact rb_leaf 0xFB (imm := uleb 0x13 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide) fun s => by
      simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case select ts =>
    cases ts with
    | none =>
      exact rb_leaf 0x1B (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    | some _ => simp [basicLeaf] at hbasic
  case mulWide sg =>
    cases sg
    · exact rb_leaf 0xFC (imm := uleb 0x15) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFC (imm := uleb 0x16) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i64ExtendI32 sg =>
    cases sg
    · exact rb_leaf 0xAC (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xAD (imm := []) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case i31Get sg =>
    cases sg
    · exact rb_leaf 0xFB (imm := uleb 0x1D) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFB (imm := uleb 0x1E) (by emits_tac) (by decide) fun s => by
        simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case structGet sg x y =>
    obtain ⟨hx, hy⟩ : x < 2 ^ 32 ∧ y < 2 ^ 32 := by simpa [Fits.instr] using hf
    rcases sg with _ | _ | _
    · exact rb_leaf 0xFB (imm := uleb 0x02 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFB (imm := uleb 0x03 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFB (imm := uleb 0x04 ++ (uleb x ++ uleb y)) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case arrayGet sg x =>
    have hx : x < 2 ^ 32 := by simpa [Fits.instr] using hf
    rcases sg with _ | _ | _
    · exact rb_leaf 0xFB (imm := uleb 0x0B ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFB (imm := uleb 0x0C ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
    · exact rb_leaf 0xFB (imm := uleb 0x0D ++ uleb x) (by emits_tac) (by decide)
        fun s => by simp only [UInt8.reduceToNat, plainInstr]; reads_tac
  case brTable ls d =>
    obtain ⟨hl, hls, hd⟩ : ls.length < 2 ^ 32 ∧ (∀ l ∈ ls, l < 2 ^ 32) ∧ d < 2 ^ 32 := by
      simpa [Fits.instr] using hf
    obtain ⟨bv, ev, rv⟩ := rb_vec (fun l => Binary.u32 l "label") (u32 "label") id ls "label" hl
      fun l h => ⟨_, emits_u32 _ (hls l h), reads_u32 _ (hls l h)⟩
    refine rb_leaf 0x0E (imm := bv ++ uleb d) ?_ (by decide) fun s => ?_
    · have := emits_seq (emits_byte 0x0E) (emits_seq ev (emits_u32 "label" hd))
      simpa [Binary.instr] using this
    · simp only [UInt8.reduceToNat, plainInstr]
      simp only [List.map_id] at rv
      exact reads_bind rv (reads_bind_nil (reads_u32 _ hd) (reads_pure _))
  all_goals simp [basicLeaf] at hbasic

/-! ## Block types and sequences -/

theorem readsN_peek_bind {α : Type} {f : Option Nat → Dec α} {b : UInt8} {bs : List UInt8} {a : α}
    (h : ReadsN (f (some b.toNat)) (b :: bs) a) : ReadsN (peekByte? >>= f) (b :: bs) a := by
  intro c rest hh hp hc
  obtain ⟨hlt, hb⟩ := reads_cons_eq (by simpa using hc)
  have := h c rest hh hp hc
  simpa [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hlt, hb] using this

theorem readsN_ite_true {α : Type} {p : Prop} [Decidable p] {d e : Dec α} {bs : List UInt8} {a : α}
    (hp : p) (h : ReadsN d bs a) : ReadsN (if p then d else e) bs a := by
  simp only [hp, ↓reduceIte]; exact h

theorem readsN_ite_false {α : Type} {p : Prop} [Decidable p] {d e : Dec α} {bs : List UInt8} {a : α}
    (hp : ¬ p) (h : ReadsN e bs a) : ReadsN (if p then d else e) bs a := by
  simp only [hp, ↓reduceIte]; exact h

/-- The first byte of the signed writer's bytes for a non-negative value: below `0x40`, or
a continuation byte. -/
theorem sleb_head (i : Nat) : ∃ b bs, sleb (i : Int) = b :: bs ∧ (b.toNat < 0x40 ∨ 0x80 ≤ b.toNat) := by
  by_cases h : (-64 : Int) ≤ i ∧ (i : Int) < 64
  · rw [sleb_small h]
    exact ⟨_, _, rfl, Or.inl (by rw [toNat_small (by omega)]; omega)⟩
  · rw [sleb_big h]
    exact ⟨_, _, rfl, Or.inr (by rw [toNat_small (by omega)]; omega)⟩

theorem reads_peekByte_bind {α : Type} {f : Option Nat → Dec α} {b : UInt8} {bs : List UInt8}
    {a : α} (h : Reads (f (some b.toNat)) (b :: bs) a) : Reads (peekByte? >>= f) (b :: bs) a := by
  intro c rest hp hc
  obtain ⟨hlt, hb⟩ := reads_cons_eq (by simpa using hc)
  have := h c rest hp hc
  simpa [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hlt, hb] using this

theorem rb_blockType_reads (ty : Option (BlockType Spelling.binary)) (hf : Fits.blockType ty) :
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
    exact reads_bind_nil (reads_pos_bind fun s =>
      reads_readByte_bind _ b (rd s)) (reads_pure _)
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

theorem rb_blockType (ty : Option (BlockType Spelling.binary)) (hf : Fits.blockType ty) :
    ∃ bs, Emits (Binary.blockType ty) bs ∧ ReadsN blockType bs ty := by
  obtain ⟨bs, e, r⟩ := rb_blockType_reads ty hf
  exact ⟨bs, e, readsN_of_reads r⟩

/-- An empty sequence: its terminator, read from any cursor. -/
theorem reads_seq_nil (m : Nat) (t : UInt8) (ht : isTerminator t.toNat = true)
    (h18 : t.toNat ≠ 0x18) : Reads (seq (m + 1)) [t] ([], t.toNat) := by
  unfold seq
  refine reads_peekByte_bind ?_
  simp only [ht, ↓reduceIte, h18]
  exact reads_bind_nil (reads_readByte _ t) (reads_pure _)

theorem readsN_seq_nil (m : Nat) (t : UInt8) (ht : isTerminator t.toNat = true)
    (h18 : t.toNat ≠ 0x18) : ReadsN (seq (m + 1)) [t] ([], t.toNat) :=
  readsN_of_reads (reads_seq_nil m t ht h18)

theorem readsN_seq_cons {m : Nat} {b : UInt8} {bs rest : List UInt8} {i : BInstr}
    {is : List BInstr} {t : Nat} (hb : isTerminator b.toNat = false)
    (hi : ReadsN (instr m) (b :: bs) i) (hs : ReadsN (seq m) rest (is, t)) :
    ReadsN (seq (m + 1)) (b :: bs ++ rest) (i :: is, t) := by
  unfold seq
  refine readsN_peek_bind ?_
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  exact readsN_bind hi (readsN_bind_nil hs (readsN_pure _))

/-- An instruction sequence followed by a terminator other than `delegate`. -/
theorem rb_seq (l : List BInstr) (h : ∀ i ∈ l, InstrRB i) (t : UInt8)
    (ht : isTerminator t.toNat = true) (h18 : t.toNat ≠ 0x18) :
    ∃ bs, Emits (Binary.instrs l) bs ∧
      ∀ fuel, 3 * (bs.length + 1) < fuel → ReadsN (seq fuel) (bs ++ [t]) (l, t.toNat) := by
  induction l with
  | nil =>
    refine ⟨[], by simpa [Binary.instrs] using emits_pure, fun fuel hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simpa using readsN_seq_nil k t ht h18
  | cons i is ih =>
    obtain ⟨b, bs, e, hb, rd⟩ := h i List.mem_cons_self
    obtain ⟨bs', e', rd'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨b :: bs ++ bs', ?_, fun fuel hf => ?_⟩
    · simpa [Binary.instrs] using emits_seq e e'
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.length_append, List.length_cons] at hf
      have := readsN_seq_cons hb (rd k (by simp; omega)) (rd' k (by omega))
      simpa using this

theorem readsN_body {k : Nat} {bs : List UInt8} {l : List BInstr} (w : String)
    (h : ReadsN (seq k) bs (l, 0x0B)) : ReadsN (body (k + 1) w) bs l := by
  unfold body
  exact readsN_bind_nil h (readsN_ite_true rfl (readsN_pure _))

/-- Enter `instr` for a structured opcode: read past the position, hints and opcode. -/
macro "instr_enter" op:term : tactic => `(tactic| (
  unfold instr
  refine readsN_pos_bind fun s => readsN_get_bind fun c => readsN_takeHints_bind _ ?_
  refine readsN_bind (readsN_of_reads (reads_readByte _ $op)) ?_
  simp only [UInt8.reduceToNat]))

theorem rb_block (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, InstrRB i) : InstrRB (.block () ty b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType ty hty
  obtain ⟨bb, eb, rb⟩ := rb_seq b hb 0x0B rfl (by decide)
  refine ⟨0x02, bt ++ (bb ++ [0x0B]), ?_, rfl, fun fuel hf => ?_⟩
  · have := emits_seq (emits_byte 0x02) (emits_seq et (emits_seq eb (emits_byte 0x0B)))
    simpa [Binary.instr] using this
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    instr_enter 0x02
    refine readsN_congr (readsN_bind rt (readsN_bind_nil (readsN_body _ (rb j (by simp at hf ⊢; omega)))
      ?_)) rfl
    simpa using readsN_pure _

theorem rb_loop (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, InstrRB i) : InstrRB (.loop () ty b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType ty hty
  obtain ⟨bb, eb, rb⟩ := rb_seq b hb 0x0B rfl (by decide)
  refine ⟨0x03, bt ++ (bb ++ [0x0B]), ?_, rfl, fun fuel hf => ?_⟩
  · have := emits_seq (emits_byte 0x03) (emits_seq et (emits_seq eb (emits_byte 0x0B)))
    simpa [Binary.instr] using this
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    instr_enter 0x03
    refine readsN_congr (readsN_bind rt (readsN_bind_nil (readsN_body _ (rb j (by simp at hf ⊢; omega)))
      ?_)) rfl
    simpa using readsN_pure _

theorem rb_if (ty : Option (BlockType Spelling.binary)) (t e : List BInstr)
    (hty : Fits.blockType ty) (ht : ∀ i ∈ t, InstrRB i) (he : ∀ i ∈ e, InstrRB i) :
    InstrRB (.if () ty t e) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType ty hty
  cases e with
  | nil =>
    obtain ⟨tb, etb, rtb⟩ := rb_seq t ht 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ (tb ++ [0x0B]), ?_, rfl, fun fuel hf => ?_⟩
    · have := emits_seq (emits_byte 0x04) (emits_seq et (emits_seq etb (emits_byte 0x0B)))
      simpa [Binary.instr] using this
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      instr_enter 0x04
      refine readsN_congr (readsN_bind rt (readsN_bind_nil (rtb k (by simp at hf ⊢; omega)) ?_)) rfl
      simpa using readsN_pure _
  | cons x xs =>
    obtain ⟨tb, etb, rtb⟩ := rb_seq t ht 0x05 rfl (by decide)
    obtain ⟨eb, eeb, reb⟩ := rb_seq (x :: xs) he 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ ((tb ++ [0x05]) ++ (eb ++ [0x0B])), ?_, rfl, fun fuel hf => ?_⟩
    · have := emits_seq (emits_byte 0x04) (emits_seq et (emits_seq etb
        (emits_seq (emits_seq (emits_byte 0x05) eeb) (emits_byte 0x0B))))
      simpa [Binary.instr] using this
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
      instr_enter 0x04
      refine readsN_congr (readsN_bind rt (readsN_bind (rtb (j + 1) (by simp at hf ⊢; omega))
        ?_)) rfl
      simp only [UInt8.reduceToNat, ↓reduceIte]
      refine readsN_bind_nil (readsN_body _ (reb j (by simp at hf ⊢; omega))) ?_
      simpa using readsN_pure _

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

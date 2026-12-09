module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrRef

public section

/-! # Readback of exception-handling blocks: `try_table` and legacy `try` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-- Bounds of a `try_table` catch clause. -/
abbrev CatchFits : Catch Spelling.binary → Prop := Fits.catchClause

theorem rb_catchClause (c : Catch Spelling.binary) (h : CatchFits c) :
    ∃ bs, Emits (Binary.catchClause c) bs ∧ Reads catchClause bs c := by
  cases c with
  | «catch» t l =>
    obtain ⟨ht, hl⟩ := h
    refine ⟨_, emits_seq (emits_byte 0) (emits_seq (emits_u32 _ ht) (emits_u32 _ hl)), ?_⟩
    unfold catchClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
    simp; exact reads_bind (reads_u32 _ ht) (reads_map (reads_u32 _ hl))
  | catchRef t l =>
    obtain ⟨ht, hl⟩ := h
    refine ⟨_, emits_seq (emits_byte 1) (emits_seq (emits_u32 _ ht) (emits_u32 _ hl)), ?_⟩
    unfold catchClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
    simp; exact reads_bind (reads_u32 _ ht) (reads_map (reads_u32 _ hl))
  | catchAll l =>
    have hl : l < 2 ^ 32 := h
    refine ⟨_, emits_seq (emits_byte 2) (emits_u32 _ hl), ?_⟩
    unfold catchClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
    simp; exact reads_map (reads_u32 _ hl)
  | catchAllRef l =>
    have hl : l < 2 ^ 32 := h
    refine ⟨_, emits_seq (emits_byte 3) (emits_u32 _ hl), ?_⟩
    unfold catchClause
    refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
    simp; exact reads_map (reads_u32 _ hl)

theorem rb_tryTable (ty : Option (BlockType Spelling.binary)) (cs : List (Catch Spelling.binary))
    (b : List BInstr) (hty : Fits.blockType ty) (hl : cs.length < 2 ^ 32)
    (hcs : ∀ c ∈ cs, CatchFits c) (hb : ∀ i ∈ b, InstrRB i) : InstrRB (.tryTable () ty cs b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType ty hty
  obtain ⟨bc, ec, rc⟩ := rb_vec Binary.catchClause catchClause id cs "catch clause" hl
    fun c hc => rb_catchClause c (hcs c hc)
  simp only [List.map_id] at rc
  obtain ⟨bb, eb, rb⟩ := rb_seq b hb 0x0B rfl (by decide)
  refine ⟨0x1F, bt ++ (bc ++ (bb ++ [0x0B])), ?_, rfl, fun fuel hf => ?_⟩
  · have := emits_seq (emits_byte 0x1F) (emits_seq et (emits_seq ec (emits_seq eb (emits_byte 0x0B))))
    simpa [Binary.instr] using this
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    instr_enter 0x1F
    refine readsN_congr (readsN_bind rt (readsN_bind (readsN_of_reads rc)
      (readsN_bind_nil (readsN_body _ (rb j (by simp at hf ⊢; omega))) ?_))) rfl
    simpa using readsN_pure _

/-! ## Legacy `try` -/

theorem readsN_map {α β : Type} {d : Dec α} {g : α → β} {bs : List UInt8} {a : α}
    (h : ReadsN d bs a) : ReadsN (g <$> d) bs (g a) := by
  intro c rest hh hp hc
  have := h c rest hh hp hc
  simp only [StateT.run, Functor.map, StateT.map] at this ⊢
  rw [this]; rfl

/-- What the writer emits after a legacy `try` body's catches: the catch-all and `end`. -/
@[expose] def tryTail : Option (List BInstr) → Enc Unit
  | some b => do Binary.byte 0x19; Binary.instrs b; Binary.byte 0x0B
  | none => Binary.byte 0x0B

/-- The handlers of a legacy `try` as the writer emits them after the body: the first
byte is the terminator that ends the body. -/
theorem rb_handlers (ca : Option (List BInstr))
    (hca : ∀ b, ca = some b → ∀ i ∈ b, InstrRB i) :
    ∀ (cs : List (Nat × List BInstr)), (∀ p ∈ cs, p.1 < 2 ^ 32 ∧ ∀ i ∈ p.2, InstrRB i) →
    ∃ t hb, Emits (do Binary.catches cs; tryTail ca) (t :: hb) ∧
      isTerminator t.toNat = true ∧ t.toNat ≠ 0x18 ∧
      ∀ fuel, 3 * (hb.length + 1) < fuel → ReadsN (handlers fuel t.toNat) hb (cs, ca)
  | [], _ => by
    cases ca with
    | none =>
      refine ⟨0x0B, [], by simpa [Binary.catches, tryTail] using emits_byte 0x0B, rfl, by decide,
        fun fuel hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      unfold handlers
      simpa using readsN_pure (([] : List (Nat × List BInstr)), (none : Option (List BInstr)))
    | some b =>
      obtain ⟨bb, eb, rb⟩ := rb_seq b (hca b rfl) 0x0B rfl (by decide)
      refine ⟨0x19, bb ++ [0x0B], ?_, rfl, by decide, fun fuel hf => ?_⟩
      · have := emits_seq (emits_byte 0x19) (emits_seq eb (emits_byte 0x0B))
        simpa [Binary.catches, tryTail] using this
      · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
        unfold handlers
        simp only [UInt8.reduceToNat]
        simp
        exact readsN_map (readsN_body _ (rb j (by simp at hf ⊢; omega)))
  | (tag, b) :: cs, h => by
    obtain ⟨htag, hb⟩ := h (tag, b) List.mem_cons_self
    obtain ⟨t', hb', e', ht', h18', r'⟩ := rb_handlers ca hca cs fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨bb, eb, rb⟩ := rb_seq b hb t' ht' h18'
    refine ⟨0x07, uleb tag ++ (bb ++ t' :: hb'), ?_, rfl, by decide, fun fuel hf => ?_⟩
    · have := emits_seq (emits_byte 0x07) (emits_seq (emits_u32 "tag index" htag) (emits_seq eb e'))
      simpa [Binary.catches] using this
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      unfold handlers
      simp only [UInt8.reduceToNat]
      simp
      have hsplit : bb ++ t' :: hb' = (bb ++ [t']) ++ hb' := by simp
      rw [hsplit]
      simp only [List.length_append, List.length_cons] at hf
      exact readsN_bind (readsN_of_reads (reads_u32 _ htag))
        (readsN_bind (rb k (by omega)) (readsN_map (r' k (by omega))))

theorem rb_try (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (cs : List (Nat × List BInstr)) (ca : Option (List BInstr)) (hty : Fits.blockType ty)
    (hb : ∀ i ∈ b, InstrRB i) (hcs : ∀ p ∈ cs, p.1 < 2 ^ 32 ∧ ∀ i ∈ p.2, InstrRB i)
    (hca : ∀ c, ca = some c → ∀ i ∈ c, InstrRB i) : InstrRB (.try () ty b cs ca) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType ty hty
  obtain ⟨t, hh, eh, ht, h18, rh⟩ := rb_handlers ca hca cs hcs
  obtain ⟨bb, eb, rb⟩ := rb_seq b hb t ht h18
  refine ⟨0x06, bt ++ ((bb ++ [t]) ++ hh), ?_, rfl, fun fuel hf => ?_⟩
  · have := emits_seq (emits_byte 0x06) (emits_seq et (emits_seq eb eh))
    unfold Binary.instr
    cases ca <;> simpa [tryTail] using this
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    instr_enter 0x06
    refine readsN_congr (readsN_bind rt (readsN_bind (rb k (by omega))
      (readsN_bind_nil (rh k (by omega)) ?_))) rfl
    simpa using readsN_pure _

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

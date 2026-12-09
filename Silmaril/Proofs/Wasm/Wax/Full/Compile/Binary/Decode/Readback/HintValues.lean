module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Bodies

public section

/-! # The values in the writer's hint table

The writer records a hint for each `hinted` node it meets, at the node's offset. So the
hint values of its table are those of the `hinted` nodes, in pre-order: the values
`detachHints` collects (`expr_hvals`, `codeBody_hvals`). The offsets are the business of
`Hints`; this file only follows the values. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Binary (Out uleb)

/-- The hint values of a table, in table order. -/
@[expose] def hvals (E : List (Nat × Hints Nat)) : List (Hints Nat) := E.map (·.2)

@[simp] theorem hvals_shiftH (p : Nat) (E : List (Nat × Hints Nat)) :
    hvals (shiftH p E) = hvals E := by
  simp [hvals, shiftH, Function.comp_def]

@[simp] theorem hvals_append (A B : List (Nat × Hints Nat)) :
    hvals (A ++ B) = hvals A ++ hvals B := List.map_append

@[simp] theorem hvals_cons (x : Nat × Hints Nat) (E : List (Nat × Hints Nat)) :
    hvals (x :: E) = x.2 :: hvals E := rfl

@[simp] theorem hvals_nil : hvals [] = [] := rfl

/-- The writer emits instruction `i` with a table whose values are the ones `detachInstr`
collects. -/
@[expose] def HVI (i : BInstr) : Prop :=
  ∀ n, ∃ bs E, EmitsH (Binary.instr i) bs E ∧ hvals E = hvals (detachInstr i n).2.2

/-- `HVI` for a sequence. -/
@[expose] def HVL (l : List BInstr) : Prop :=
  ∀ n, ∃ bs E, EmitsH (Binary.instrs l) bs E ∧ hvals E = hvals (detachList l n).2.2

theorem detach_leaf : ∀ (j : BInstr), structuredInstr j = false → ∀ n, (detachInstr j n).2.2 = [] := by
  intro j hj n
  cases j <;> simp_all [structuredInstr, detachInstr]

theorem hv_seq : ∀ (l : List BInstr), (∀ i ∈ l, HVI i) → HVL l
  | [], _ => fun n => ⟨[], [], emitsH_of_emits (by simpa [Binary.instrs] using emits_pure),
      by simp [detachList]⟩
  | i :: is, h => fun n => by
    obtain ⟨b₁, E₁, e₁, h₁⟩ := h i List.mem_cons_self n
    obtain ⟨b₂, E₂, e₂, h₂⟩ := hv_seq is (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (detachInstr i n).2.1
    refine ⟨b₁ ++ b₂, E₁ ++ shiftH b₁.length E₂, ?_, ?_⟩
    · simpa [Binary.instrs] using emitsH_seq e₁ e₂
    · simp [detachList, h₁, h₂]

theorem hv_handlers (ca : Option (List BInstr)) (hca : ∀ c, ca = some c → HVL c) :
    ∀ (cs : List (Nat × List BInstr)), (∀ q ∈ cs, q.1 < 2 ^ 32 ∧ HVL q.2) → ∀ k,
    ∃ bs E, EmitsH (do Binary.catches cs; tryTail ca) bs E ∧
      hvals E = hvals (detachCatches cs k).2.2 ++ hvals (detachOpt ca (detachCatches cs k).2.1).2.2
  | [], _, k => by
    cases ca with
    | none =>
      have e0 : Emits (do Binary.catches []; tryTail none) [(0x0B : Nat).toUInt8] := by
        simpa [Binary.catches, tryTail] using emits_byte 0x0B
      exact ⟨_, [], emitsH_of_emits e0, by simp [detachCatches, detachOpt]⟩
    | some b =>
      obtain ⟨bb, Eb, eb, hEb⟩ := hca b rfl k
      refine ⟨[(0x19 : Nat).toUInt8] ++ (bb ++ [(0x0B : Nat).toUInt8]), shiftH 1 Eb, ?_, ?_⟩
      · have := emitsH_seq (emitsH_of_emits (emits_byte 0x19)) (emitsH_seq eb
          (emitsH_of_emits (emits_byte 0x0B)))
        simpa [Binary.catches, tryTail] using this
      · simp [detachCatches, detachOpt, hEb]
  | (tag, b) :: cs, h, k => by
    obtain ⟨htag, hb⟩ := h (tag, b) List.mem_cons_self
    obtain ⟨bb, Eb, eb, hEb⟩ := hb k
    obtain ⟨bh, E', e', hE'⟩ := hv_handlers ca hca cs (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (detachList b k).2.1
    refine ⟨[(0x07 : Nat).toUInt8] ++ (uleb tag ++ (bb ++ bh)),
      shiftH (1 + (uleb tag).length) Eb ++ shiftH (1 + ((uleb tag).length + bb.length)) E', ?_, ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x07)) (emitsH_seq
        (emitsH_of_emits (emits_u32 "tag index" htag)) (emitsH_seq eb e'))
      simpa [Binary.catches] using this
    · simp [detachCatches, hEb, hE']

theorem hvi_hinted (h : Hints Nat) {j : BInstr} (hj : HVI j) : HVI (.hinted h j) := fun n => by
  obtain ⟨bs, E, e, hE⟩ := hj n
  exact ⟨bs, (0, h) :: E, emitsH_hinted h e, by simp [detachInstr, hE]⟩

theorem hvi_leaf {j : BInstr} (hf : Fits.instr j) (hs : structuredInstr j = false) : HVI j :=
  fun n => by
    obtain ⟨op, imm, he, -⟩ := rb_leaf_fits _ hf hs
    exact ⟨_, [], emitsH_of_emits he, by simp [detach_leaf _ hs n]⟩

theorem hvi_block (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, HVI i) : HVI (.block () ty b) := fun n => by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨bb, E, eb, hE⟩ := hv_seq b hb (n + 1)
  refine ⟨[(0x02 : Nat).toUInt8] ++ (bt ++ (bb ++ [(0x0B : Nat).toUInt8])),
    shiftH (1 + bt.length) E, ?_, ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x02)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))))
    simpa [Binary.instr] using this
  · simp [detachInstr, hE]

theorem hvi_loop (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (hty : Fits.blockType ty) (hb : ∀ i ∈ b, HVI i) : HVI (.loop () ty b) := fun n => by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨bb, E, eb, hE⟩ := hv_seq b hb (n + 1)
  refine ⟨[(0x03 : Nat).toUInt8] ++ (bt ++ (bb ++ [(0x0B : Nat).toUInt8])),
    shiftH (1 + bt.length) E, ?_, ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x03)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))))
    simpa [Binary.instr] using this
  · simp [detachInstr, hE]

theorem hvi_if (ty : Option (BlockType Spelling.binary)) (t e : List BInstr)
    (hty : Fits.blockType ty) (ht : ∀ i ∈ t, HVI i) (he : ∀ i ∈ e, HVI i) :
    HVI (.if () ty t e) := fun n => by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨tb, Et, etb, hEt⟩ := hv_seq t ht (n + 1)
  cases e with
  | nil =>
    refine ⟨[(0x04 : Nat).toUInt8] ++ (bt ++ (tb ++ [(0x0B : Nat).toUInt8])),
      shiftH (1 + bt.length) Et, ?_, ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x04)) (emitsH_seq (emitsH_of_emits et)
        (emitsH_seq etb (emitsH_of_emits (emits_byte 0x0B))))
      simpa [Binary.instr] using this
    · simp [detachInstr, detachList, hEt]
  | cons x xs =>
    obtain ⟨eb, Ee, eeb, hEe⟩ := hv_seq (x :: xs) he (detachList t (n + 1)).2.1
    refine ⟨[(0x04 : Nat).toUInt8] ++ (bt ++ (tb ++ (([(0x05 : Nat).toUInt8] ++ eb) ++
        [(0x0B : Nat).toUInt8]))),
      shiftH (1 + bt.length) Et ++ shiftH (1 + (bt.length + (tb.length + 1))) Ee, ?_, ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x04)) (emitsH_seq (emitsH_of_emits et)
        (emitsH_seq etb (emitsH_seq (emitsH_seq (emitsH_of_emits (emits_byte 0x05)) eeb)
          (emitsH_of_emits (emits_byte 0x0B)))))
      simpa [Binary.instr, Nat.add_assoc] using this
    · simp [detachInstr, hEt, hEe]

theorem hvi_tryTable (ty : Option (BlockType Spelling.binary))
    (cs : List (Catch Spelling.binary)) (b : List BInstr) (hty : Fits.blockType ty)
    (hl : cs.length < 2 ^ 32) (hcs : ∀ c ∈ cs, Fits.catchClause c) (hb : ∀ i ∈ b, HVI i) :
    HVI (.tryTable () ty cs b) := fun n => by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨bc, ec, -⟩ := rb_vec Binary.catchClause catchClause id cs "catch clause" hl
    fun c hc => rb_catchClause c (hcs c hc)
  obtain ⟨bb, E, eb, hE⟩ := hv_seq b hb (n + 1)
  refine ⟨[(0x1F : Nat).toUInt8] ++ (bt ++ (bc ++ (bb ++ [(0x0B : Nat).toUInt8]))),
    shiftH (1 + (bt.length + bc.length)) E, ?_, ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x1F)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq (emitsH_of_emits ec) (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B)))))
    simpa [Binary.instr, Nat.add_assoc] using this
  · simp [detachInstr, hE]

theorem hvi_try (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (cs : List (Nat × List BInstr)) (ca : Option (List BInstr)) (hty : Fits.blockType ty)
    (hb : ∀ i ∈ b, HVI i) (hcs : ∀ q ∈ cs, q.1 < 2 ^ 32 ∧ ∀ i ∈ q.2, HVI i)
    (hca : ∀ c, ca = some c → ∀ i ∈ c, HVI i) : HVI (.try () ty b cs ca) := fun n => by
  obtain ⟨bt, et, -⟩ := rb_blockType_reads ty hty
  obtain ⟨bb, Eb, eb, hEb⟩ := hv_seq b hb (n + 1)
  obtain ⟨bh, Eh, eh, hEh⟩ := hv_handlers ca (fun c hc => hv_seq c (hca c hc))
    cs (fun q hq => ⟨(hcs q hq).1, hv_seq q.2 (hcs q hq).2⟩) (detachList b (n + 1)).2.1
  refine ⟨[(0x06 : Nat).toUInt8] ++ (bt ++ (bb ++ bh)),
    shiftH (1 + bt.length) Eb ++ shiftH (1 + (bt.length + bb.length)) Eh, ?_, ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x06)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb eh))
    unfold Binary.instr
    cases ca <;> simpa [tryTail, Nat.add_assoc] using this
  · simp [detachInstr, hEb, hEh]

mutual
theorem hv_instr : ∀ {i : BInstr}, HFits.instr i → HVI i
  | _, .wrap h hj => hvi_hinted h (hv_core hj)
  | _, .bare hj => hv_core hj
theorem hv_core : ∀ {j : BInstr}, HFits.core j → HVI j
  | _, .leaf hf hs => hvi_leaf hf hs
  | _, .block hty hb => hvi_block _ _ hty (hv_instrs hb)
  | _, .loop hty hb => hvi_loop _ _ hty (hv_instrs hb)
  | _, .if hty ht he => hvi_if _ _ _ hty (hv_instrs ht) (hv_instrs he)
  | _, .tryTable hty hl hcs hb => hvi_tryTable _ _ _ hty hl hcs (hv_instrs hb)
  | _, .try hty hb hcs hca =>
      hvi_try _ _ _ _ hty (hv_instrs hb) (hv_handlers_fits hcs) (hv_catchAll_fits hca)
theorem hv_instrs : ∀ {l : List BInstr}, HFits.instrs l → ∀ i ∈ l, HVI i
  | _, .nil => by simp
  | _, .cons hi hl => fun j hj =>
      match List.mem_cons.mp hj with
      | .inl h => h ▸ hv_instr hi
      | .inr h => hv_instrs hl j h
theorem hv_handlers_fits : ∀ {cs : List (Nat × List BInstr)}, HFits.handlers cs →
    ∀ q ∈ cs, q.1 < 2 ^ 32 ∧ ∀ i ∈ q.2, HVI i
  | _, .nil => by simp
  | _, .cons ht hb hcs => fun q hq =>
      match List.mem_cons.mp hq with
      | .inl h => h ▸ ⟨ht, hv_instrs hb⟩
      | .inr h => hv_handlers_fits hcs q h
theorem hv_catchAll_fits : ∀ {ca : Option (List BInstr)}, HFits.catchAll ca →
    ∀ c, ca = some c → ∀ i ∈ c, HVI i
  | _, .none => by simp
  | _, .some hb => fun c hc => by cases hc; exact hv_instrs hb
end

/-- The values of the writer's hint table for an expression of the hinted fragment are the
values `detachHints` collects from it. -/
theorem expr_hvals (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) :
    hvals o.hints.toList = hvals (detachHints e).2 := by
  obtain ⟨bs, E, eb, hE⟩ := hv_seq e (hv_instrs hf) 0
  have e' := (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))) {}
  have : Binary.expr e = (Binary.instrs e >>= fun _ => Binary.byte 0x0B) := rfl
  rw [← this, h] at e'
  cases e'
  simp [detachHints, hE]

/-- The same for the writer's code body of a body with hints attached by ordinal. -/
theorem codeBody_hvals (c : Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) (hb : Fits.instrs c.body)
    {hs : List (Nat × Hints Nat)} {b' : List BInstr} (ha : attachHints hs c.body = .ok b')
    {o : Out} (ho : ∀ s, (Binary.codeBody { c with body := b' }).run s = .ok (o, s)) :
    hvals o.hints.toList = hvals (detachHints b').2 := by
  obtain ⟨bl, el, -⟩ := rb_locals c.locals hn hl
  have hf' := hfits_attachHints hb ha
  obtain ⟨be, E, eb, hE⟩ := hv_seq b' (hv_instrs hf') 0
  have eb' := emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B))
  have : Binary.expr b' = (Binary.instrs b' >>= fun _ => Binary.byte 0x0B) := rfl
  rw [← this] at eb'
  have e := (emitsH_seq (emitsH_of_emits el) eb') {}
  have hrun : (Binary.codeBody { c with body := b' }).run {} =
      .ok ((⟨(bl ++ (be ++ [(0x0B : Nat).toUInt8])).toArray,
        (shiftH bl.length (E ++ shiftH be.length [])).toArray⟩ : Out), ({} : Out)) := by
    simp only [Binary.codeBody, Binary.sub, Binary.run]
    simp only [StateT.run] at e ⊢
    rw [e]
    simp [Except.map, pure, StateT.pure, Except.pure]
  rw [ho] at hrun
  cases hrun
  simp [detachHints, hE]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

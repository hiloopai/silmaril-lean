module

public import Silmaril.Wasm.Binary.Core.Readback.Defs

public section

/-! # Read-back combinators, bytes, LEB128, vectors and names -/

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binary.Core.Decode

/-! ## Cursors -/

theorem rest_advance {c : Cursor} {bs rest : Bytes} (h : c.rest = bs ++ rest) :
    ({ c with pos := c.pos + bs.length } : Cursor).rest = rest := by
  simp only [Cursor.rest] at h ⊢
  rw [← List.drop_drop, h, List.drop_left]

theorem pos_advance {c : Cursor} {bs rest : Bytes} (hc : c.pos ≤ c.bytes.size)
    (h : c.rest = bs ++ rest) : c.pos + bs.length ≤ c.bytes.size := by
  have := congrArg List.length h
  simp only [Cursor.rest, List.length_drop, Array.length_toList, ByteArray.size_data,
    List.length_append] at this
  omega

theorem remaining_eq {c : Cursor} {bs : Bytes} (h : c.rest = bs) :
    c.bytes.size - c.pos = bs.length := by
  have := congrArg List.length h
  simp only [Cursor.rest, List.length_drop, Array.length_toList, ByteArray.size_data] at this
  exact this

/-! ## Combinators -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem rb_pure {α : Type} (a : α) : ReadsBack (pure a : DecodeM α) [] a := by
  intro c rest _ _
  rfl

theorem rb_bind {α β : Type} {p : DecodeM α} {f : α → DecodeM β} {bs bs' : Bytes}
    {a : α} {b : β} (hp : ReadsBack p bs a) (hf : ReadsBack (f a) bs' b) :
    ReadsBack (p >>= f) (bs ++ bs') b := by
  intro c rest hc h
  rw [List.append_assoc] at h
  rw [StateT.run_bind, hp hc h]
  change (f a).run _ = _
  rw [hf (pos_advance hc h) (rest_advance h)]
  simp only [List.length_append, Nat.add_assoc]

theorem rb_bind_nil {α β : Type} {p : DecodeM α} {f : α → DecodeM β} {bs : Bytes}
    {a : α} {b : β} (hp : ReadsBack p bs a) (hf : ReadsBack (f a) [] b) :
    ReadsBack (p >>= f) bs b := by
  simpa using rb_bind hp hf

theorem rb_map {α β : Type} {p : DecodeM α} {bs : Bytes} {a : α} (g : α → β)
    (hp : ReadsBack p bs a) : ReadsBack (p >>= fun x => (Pure.pure (g x) : DecodeM β)) bs (g a) :=
  rb_bind_nil hp (rb_pure _)

theorem rb_congr {α : Type} {p : DecodeM α} {bs bs' : Bytes} {a : α}
    (hp : ReadsBack p bs a) (h : bs = bs') : ReadsBack p bs' a := h ▸ hp

/-! ## Bytes -/

theorem readByte_run {c : Cursor} {b : UInt8} {t : Bytes} (h : c.rest = b :: t) :
    readByte.run c = .ok (b, { c with pos := c.pos + 1 }) := by
  have len := remaining_eq h
  simp only [List.length_cons] at len
  have bound : c.pos < c.bytes.size := by omega
  have eq := congrArg (·[0]?) h
  simp only [Cursor.rest, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at eq
  have atPos : c.bytes[c.pos] = b := by
    rw [List.getElem?_eq_getElem (by simpa using bound)] at eq
    simpa [ByteArray.getElem_eq_getElem_data] using Option.some.inj eq
  simp [readByte, StateT.run_bind, StateT.run_get, StateT.run_set, bound, atPos]
  rfl

theorem readByte_readsBack (b : UInt8) : ReadsBack readByte [b] b := by
  intro c rest _ h
  exact readByte_run h

theorem readByte_complete : Complete Byte readByte := by
  intro bs a h
  cases h
  exact readByte_readsBack _

theorem peekByte_run {c : Cursor} {b : UInt8} {t : Bytes} (h : c.rest = b :: t) :
    peekByte.run c = .ok (some b, c) := by
  have len := remaining_eq h
  simp only [List.length_cons] at len
  have bound : c.pos < c.bytes.size := by omega
  have eq := congrArg (·[0]?) h
  simp only [Cursor.rest, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at eq
  have atPos : c.bytes[c.pos] = b := by
    rw [List.getElem?_eq_getElem (by simpa using bound)] at eq
    simpa [ByteArray.getElem_eq_getElem_data] using Option.some.inj eq
  have atPos' : c.bytes[c.pos]? = some b := by rw [getElem?_pos c.bytes c.pos bound, atPos]
  simp only [peekByte, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, atPos']
  rfl

/-- A peek followed by a reader that starts with the peeked byte. -/
theorem rb_peek {α : Type} {f : Option UInt8 → DecodeM α} {b : UInt8} {t : Bytes} {a : α}
    (hf : ReadsBack (f (some b)) (b :: t) a) : ReadsBack (peekByte >>= f) (b :: t) a := by
  intro c rest hc h
  rw [StateT.run_bind, peekByte_run h]
  exact hf hc h

theorem readBytes_readsBack (bs : Bytes) :
    ReadsBack (readBytes bs.length) bs bs.toByteArray := by
  intro c rest hc h
  have fits := pos_advance hc h
  simp only [readBytes, StateT.run_bind, StateT.run_get, pure_bind, fits, ↓reduceIte,
    StateT.run_set, StateT.run_pure]
  have eq : extractForKernel c.bytes c.pos (c.pos + bs.length) = bs.toByteArray := by
    apply ByteArray.ext (Array.ext' ?_)
    simp only [extractForKernel, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    rw [show c.bytes.data.toList.drop c.pos = bs ++ rest from h, List.take_left]
    simp
  rw [eq]
  rfl

/-! ## LEB128 -/

theorem readU_go_readsBack {M : Nat} {bs : Bytes} {m : Nat} (h : UN M bs m) :
    ∀ (shift fuel : Nat), bs.length ≤ fuel → ReadsBack (readU.go shift fuel) bs (m * 2 ^ shift) := by
  induction h with
  | byte n h₁ _ =>
    intro shift fuel hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    intro c rest _ hc
    rw [readU.go, StateT.run_bind, readByte_run hc, ok_bind]
    simp only [Nat.reducePow] at h₁
    simp only [h₁, ↓reduceIte, Nat.mod_eq_of_lt h₁]
    rfl
  | @cont N n b m h₁ _ _ ih =>
    intro shift fuel hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    intro c rest hp hc
    have hc' : c.rest = [n] ++ (b ++ rest) := by simpa using hc
    rw [readU.go, StateT.run_bind, readByte_run hc, ok_bind]
    have hn := n.toNat_lt
    simp only [Nat.reducePow] at h₁
    simp only [show ¬ n.toNat < 128 by omega, ↓reduceIte]
    have hi := ih (shift + 7) fuel (by simp at hf; omega) (pos_advance hp hc') (rest_advance hc')
    simp only [List.length_singleton] at hi
    rw [StateT.run_bind, hi, ok_bind]
    change Except.ok _ = _
    congr 2
    · rw [Nat.pow_add, show n.toNat % 128 = n.toNat - 128 by omega]
      simp only [Nat.reducePow]
      grind
    · simp only [List.length_cons, Cursor.mk.injEq, true_and]
      omega

theorem readU_complete {N : Nat} (hN : 0 < N) : Complete (UN N) (readU N) := by
  intro bs n h
  unfold readU
  have hgo := readU_go_readsBack h 0 ((N + 6) / 7) (UN.length_le hN h)
  simp only [Nat.pow_zero, Nat.mul_one] at hgo
  refine rb_bind_nil hgo ?_
  simp only [UN.lt_two_pow h, ↓reduceIte]
  exact rb_pure n

theorem readS_go_readsBack {M : Nat} {bs : Bytes} {i : Int} (h : SN M bs i) :
    ∀ (shift fuel : Nat) (acc : Int), bs.length ≤ fuel →
      ReadsBack (readS.go shift fuel acc) bs (acc + i * 2 ^ shift) := by
  induction h with
  | pos n h₁ _ =>
    intro shift fuel acc hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    intro c rest _ hc
    rw [readS.go, StateT.run_bind, readByte_run hc, ok_bind]
    simp only [Nat.reducePow] at h₁
    simp only [show n.toNat < 128 by omega, show ¬ n.toNat ≥ 64 by omega, ↓reduceIte,
      Nat.mod_eq_of_lt (show n.toNat < 128 by omega)]
    rfl
  | neg n h₁ h₂ _ =>
    intro shift fuel acc hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    intro c rest _ hc
    rw [readS.go, StateT.run_bind, readByte_run hc, ok_bind]
    simp only [Nat.reducePow] at h₁ h₂
    simp only [h₂, show n.toNat ≥ 64 by omega, ↓reduceIte, Nat.mod_eq_of_lt h₂]
    change Except.ok _ = _
    congr 2
    rw [Int.pow_add]
    grind
  | @cont N n b j h₁ _ _ ih =>
    intro shift fuel acc hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    intro c rest hp hc
    have hc' : c.rest = [n] ++ (b ++ rest) := by simpa using hc
    rw [readS.go, StateT.run_bind, readByte_run hc, ok_bind]
    have hn := n.toNat_lt
    simp only [Nat.reducePow] at h₁
    simp only [show ¬ n.toNat < 128 by omega, ↓reduceIte]
    have hi := ih (shift + 7) fuel (acc + ((n.toNat % 128 : Nat) : Int) * 2 ^ shift)
      (by simp at hf; omega) (pos_advance hp hc') (rest_advance hc')
    simp only [List.length_singleton] at hi
    rw [hi]
    congr 2
    · rw [Int.pow_add, show n.toNat % 128 = n.toNat - 128 by omega]
      push_cast [show 128 ≤ n.toNat by omega]
      grind
    · simp only [List.length_cons, Cursor.mk.injEq, true_and]
      omega

theorem readS_complete {N : Nat} (hN : 0 < N) : Complete (SN N) (readS N) := by
  intro bs i h
  unfold readS
  have hgo := readS_go_readsBack h 0 ((N + 6) / 7) 0 (SN.length_le hN h)
  simp only [Int.pow_zero, Int.mul_one, Int.zero_add] at hgo
  refine rb_bind_nil hgo ?_
  obtain ⟨lo, hi⟩ := SN.bounds h
  simp only [show -(2 : Int) ^ (N - 1) ≤ i ∧ i < 2 ^ (N - 1) from ⟨by simpa using lo, hi⟩]
  exact rb_pure i

theorem readIdx_complete {k : IndexKind} : Complete Index (readIdx (k := k)) := by
  intro bs x h
  unfold readIdx
  refine rb_bind_nil (readU_complete (by decide) h) ?_
  have hx : x.toNat < 2 ^ 32 := x.value.isLt
  rw [dite_eq_left hx]
  exact rb_pure _

/-! ## Vectors -/

theorem seq_length_le {α : Type} {G : Bytes → α → Prop} (hne : ∀ {b a}, G b a → b ≠ [])
    {bs : Bytes} {xs : List α} (h : Seq G bs xs) : xs.length ≤ bs.length := by
  induction h with
  | nil => simp
  | cons hg _ ih =>
    have := List.length_pos_of_ne_nil (hne hg)
    simp only [List.length_cons, List.length_append]
    omega

theorem readVec_go_readsBack {α : Type} {G : Bytes → α → Prop} {f : DecodeM α}
    (hf : Complete G f) {bs : Bytes} {xs : List α} (h : Seq G bs xs) :
    ReadsBack (readVec.go f xs.length) bs xs := by
  induction h with
  | nil => exact rb_pure []
  | cons hg _ ih =>
    rw [List.length_cons, readVec.go]
    exact rb_bind (hf hg) (rb_bind_nil ih (rb_pure _))

/-- The count of a vector is read back when the input left after it holds at least that many
bytes. -/
theorem readCount_run {c : Cursor} {nb rest : Bytes} {n : Nat} (hn : U32 nb n)
    (hp : c.pos ≤ c.bytes.size) (hc : c.rest = nb ++ rest) (hle : n ≤ rest.length) :
    readCount.run c = .ok (n, { c with pos := c.pos + nb.length }) := by
  unfold readCount
  rw [StateT.run_bind, readU_complete (by decide) hn hp hc, ok_bind]
  have hr := remaining_eq (rest_advance hc)
  simp only [remaining, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at hr ⊢
  rw [ite_eq_left (hr ▸ hle)]
  rfl

theorem readVec_complete {α : Type} {G : Bytes → α → Prop} {f : DecodeM α}
    (hf : Complete G f) (hne : ∀ {b a}, G b a → b ≠ []) : Complete (Vec G) (readVec f) := by
  intro bs xs h
  cases h with
  | @mk nb b _ hn hs =>
  intro c rest hp hc
  rw [List.append_assoc] at hc
  unfold readVec
  rw [StateT.run_bind, readCount_run hn hp hc (by
    have := seq_length_le hne hs
    simp only [List.length_append]
    omega), ok_bind]
  rw [readVec_go_readsBack hf hs (pos_advance hp hc) (rest_advance hc)]
  simp only [List.length_append, Nat.add_assoc]

/-! ## Names -/

private theorem byte_eq {x y : UInt8} (h : x.toNat = y.toNat) : x = y := UInt8.toNat_inj.mp h

theorem utf8Char_inj {ch : Char} {b b' : Bytes} (h : Utf8Char ch b) (h' : Utf8Char ch b') :
    b = b' := by
  cases h with
  | one x _ e =>
    cases h' with
    | one y _ e' => rw [byte_eq (show x.toNat = y.toNat by omega)]
    | two => omega
    | three _ _ _ r => omega
    | four => omega
  | two x₁ x₂ _ _ _ hx₂ e =>
    have := x₁.toNat_lt
    cases h' with
    | one => omega
    | two y₁ y₂ _ _ _ hy₂ e' =>
      have := y₁.toNat_lt
      simp only [IsCont, Nat.reducePow] at hx₂ hy₂ e e'
      rw [byte_eq (show x₁.toNat = y₁.toNat by omega), byte_eq (show x₂.toNat = y₂.toNat by omega)]
    | three _ _ _ r => omega
    | four => omega
  | three x₁ x₂ x₃ _ _ hx₂ hx₃ e =>
    have := x₁.toNat_lt
    cases h' with
    | one => omega
    | two => omega
    | three y₁ y₂ y₃ _ _ hy₂ hy₃ e' =>
      have := y₁.toNat_lt
      simp only [IsCont, Nat.reducePow] at hx₂ hx₃ hy₂ hy₃ e e'
      rw [byte_eq (show x₁.toNat = y₁.toNat by omega), byte_eq (show x₂.toNat = y₂.toNat by omega),
        byte_eq (show x₃.toNat = y₃.toNat by omega)]
    | four => omega
  | four x₁ x₂ x₃ x₄ _ _ _ hx₂ hx₃ hx₄ e =>
    have := x₁.toNat_lt
    cases h' with
    | one => omega
    | two => omega
    | three _ _ _ r => omega
    | four y₁ y₂ y₃ y₄ _ _ _ hy₂ hy₃ hy₄ e' =>
      have := y₁.toNat_lt
      simp only [IsCont, Nat.reducePow] at hx₂ hx₃ hx₄ hy₂ hy₃ hy₄ e e'
      rw [byte_eq (show x₁.toNat = y₁.toNat by omega), byte_eq (show x₂.toNat = y₂.toNat by omega),
        byte_eq (show x₃.toNat = y₃.toNat by omega), byte_eq (show x₄.toNat = y₄.toNat by omega)]

theorem utf8_inj {cs : List Char} {b b' : Bytes} (h : Utf8 cs b) (h' : Utf8 cs b') : b = b' := by
  induction h generalizing b' with
  | nil => cases h'; rfl
  | cons hc _ ih =>
    cases h' with
    | cons hc' ht' => rw [utf8Char_inj hc hc', ih ht']

theorem fromUTF8_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  rw [String.toUTF8_eq_toByteArray, dite_eq_left_of_eq_true (eq_true s.isValidUTF8)]
  rfl

theorem seq_byte_eq {b bs : Bytes} (h : Seq Byte b bs) : b = bs := by
  induction h with
  | nil => rfl
  | cons hb _ ih => cases hb; rw [ih]; rfl

theorem readName_complete : Complete Name readName := by
  intro bs s h
  obtain ⟨⟨hn, hs⟩, hu⟩ := h
  cases seq_byte_eq hs
  have hu' := utf8_inj hu (Utf8.toUTF8 s)
  subst hu'
  intro c rest hp hc
  rw [List.append_assoc] at hc
  unfold readName
  rw [StateT.run_bind, readCount_run hn hp hc (by simp), ok_bind, StateT.run_bind,
    readBytes_readsBack _ (pos_advance hp hc) (rest_advance hc), ok_bind]
  have hs' : String.fromUTF8? s.toUTF8.data.toList.toByteArray = some s := by
    have e : ∀ b : ByteArray, b.data.toList.toByteArray = b := fun b =>
      ByteArray.ext (Array.ext' (by simp))
    rw [e]
    exact fromUTF8_toUTF8 s
  simp only [hs']
  simp only [List.length_append, Nat.add_assoc]
  rfl

end Silmaril.Proofs.Wasm.Binary.Core.Readback

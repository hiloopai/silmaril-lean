module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrAll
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
* `HFits.*` (`Readback.Defs`) is the fragment: `Fits.instr` skeletons with at most one
  wrapper per instruction, which is what `attachHints` produces on a `Fits.instrs` body.

Leaf immediates are read by `plainInstr`, which never touches the hint table: the leaf
laws (`LeafRB`, `rb_leaf_fits`) read from any cursor, and serve here as they serve the
hint-free law. Only the structured instructions (`block`, `loop`, `if`, `try_table`,
legacy `try`) are re-proved, since their bodies may carry hints. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Hint tables -/

/-- Hint entries moved `p` bytes on. -/
@[expose] def shiftH (p : Nat) (E : List (Nat × Hints Nat)) : List (Nat × Hints Nat) :=
  E.map fun e => (p + e.1, e.2)

/-- The entries of a hint table with offsets in `[lo, hi)`. -/
@[expose] def window (H : List (Nat × Hints Nat)) (lo hi : Nat) : List (Nat × Hints Nat) :=
  H.filter fun e => decide (lo ≤ e.1) && decide (e.1 < hi)

/-- The hints at offset `off`, in table order (what `takeHints off` collects). -/
@[expose, reducible] def pick (off : Nat) (H : List (Nat × Hints Nat)) : List (Hints Nat) :=
  hintsAt off H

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

/-- A shifted table whose entries lie in `[m, n)` lies in the window `[q + m, q + n)`. -/
theorem window_shiftH_within {E : List (Nat × Hints Nat)} {q m n lo hi : Nat}
    (h : ∀ e ∈ E, m ≤ e.1 ∧ e.1 < n) (h₁ : lo ≤ q + m) (h₂ : q + n ≤ hi) :
    window (shiftH q E) lo hi = shiftH q E :=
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
    simp only [window, pick, hintsAt, List.filter_cons] at ih ⊢
    by_cases ho : o = off
    · subst ho; simp [h₁, h₂, ih]
    · by_cases hw : lo ≤ o ∧ o < hi
      · simp [hw.1, hw.2, ho, ih]
      · have : (decide (lo ≤ o) && decide (o < hi)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [this, ho, ih]

theorem pick_out {off : Nat} {L : List (Nat × Hints Nat)} (h : ∀ e ∈ L, e.1 ≠ off) :
    pick off L = [] := by
  simp only [pick, hintsAt, List.filterMap_eq_nil_iff]
  intro e he; obtain ⟨o, x⟩ := e; simp [h _ he]

/-! ## Reading with a hint table -/

/-- `d` reads exactly `bs` and returns `a` from the cursors that carry the hint table `H` and
stand at hint offset `p`. A cursor's table need only agree with `H` offset by offset
(`pick`): its order, and so any permutation of a table with distinct offsets, does not
matter. `d` attaches hints at the offsets `ms`, in this order, and leaves
the rest of the cursor unchanged. -/
@[expose] def ReadsH {α : Type} (H : Array (Nat × Hints Nat)) (p : Nat) (d : Dec α)
    (bs : List UInt8) (a : α) (ms : List Nat) : Prop :=
  ∀ (c : Cursor) (rest : List UInt8), (∀ off, pick off c.hints.toList = pick off H.toList) →
    c.origin + c.pos = p →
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
      = ws := by rw [← hw, ← ho, ← hh]; rfl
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

/-- The entries of a hint table at strictly increasing offsets. -/
@[expose] def OffSorted (E : List (Nat × Hints Nat)) : Prop := E.Pairwise fun a b => a.1 < b.1

theorem offSorted_shiftH (q : Nat) {E : List (Nat × Hints Nat)} (h : OffSorted E) :
    OffSorted (shiftH q E) := by
  simp only [OffSorted, shiftH, List.pairwise_map]
  exact h.imp fun h => by omega

theorem offSorted_append {A B : List (Nat × Hints Nat)} (hA : OffSorted A) (hB : OffSorted B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a.1 < b.1) : OffSorted (A ++ B) :=
  List.pairwise_append.mpr ⟨hA, hB, h⟩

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
    (∀ e ∈ E, e.1 < bs.length + 1) ∧ OffSorted E ∧
    ∀ fuel, 3 * (bs.length + 1) < fuel → ∀ (H : Array (Nat × Hints Nat)) (p : Nat),
      window H.toList p (p + (bs.length + 1)) = shiftH p E →
      ReadsH H p (instr fuel) (b :: bs) i (E.map fun e => p + e.1)

/-- Readback of an unwrapped instruction `j`, under an optional wrapper `w` whose hint the
table holds at the instruction's start. The hints `E` of `j`'s own bytes lie after its
start. -/
@[expose] def CoreRB (j : BInstr) : Prop :=
  ∃ b bs E, EmitsH (Binary.instr j) (b :: bs) E ∧ isTerminator b.toNat = false ∧
    (∀ e ∈ E, 0 < e.1 ∧ e.1 < bs.length + 1) ∧ OffSorted E ∧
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
    simp only [pick, hintsAt, List.filterMap_cons, ↓reduceIte] at hout ⊢
    rw [hout]

theorem ms_entry (w : Option (Hints Nat)) (p : Nat) (M : List Nat) :
    (if w.toList = [] then [] else [p]) ++ M = (entryOpt w).map (fun e => p + e.1) ++ M := by
  cases w <;> simp [entryOpt]

theorem instrRBH_of_core {j : BInstr} (h : CoreRB j) : InstrRBH j := by
  obtain ⟨b, bs, E, e, hb, hE, hS, rd⟩ := h
  refine ⟨b, bs, E, e, hb, fun x hx => (hE x hx).2, hS, fun fuel hf H p hw => ?_⟩
  simpa [wrapOpt, entryOpt] using rd fuel hf none H p (by simpa [entryOpt] using hw)

theorem instrRBH_hinted {j : BInstr} (h : Hints Nat) (hj : CoreRB j) :
    InstrRBH (.hinted h j) := by
  obtain ⟨b, bs, E, e, hb, hE, hS, rd⟩ := hj
  refine ⟨b, bs, (0, h) :: E, emitsH_hinted h e, hb, ?_, ?_, fun fuel hf H p hw => ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact (hE x hx).2
  · exact List.pairwise_cons.mpr ⟨fun x hx => (hE x hx).1, hS⟩
  · simpa [wrapOpt, entryOpt] using rd fuel hf (some h) H p (by simpa [entryOpt] using hw)

/-! ## Leaves -/

theorem coreRB_leaf {j : BInstr} (h : LeafRB j) : CoreRB j := by
  obtain ⟨op, imm, he, ⟨h2, h3, h4, h6, h1f, ht⟩, hr⟩ := h
  refine ⟨op, imm, [], emitsH_of_emits he, ht, by simp, List.Pairwise.nil,
    fun fuel hf w H p hw => ?_⟩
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
    ∃ bs E, EmitsH (Binary.instrs l) bs E ∧ (∀ e ∈ E, e.1 < bs.length) ∧ OffSorted E ∧
      ∀ fuel, 3 * (bs.length + 1) < fuel → ∀ (H : Array (Nat × Hints Nat)) (p : Nat),
        window H.toList p (p + bs.length) = shiftH p E →
        ReadsH H p (seq fuel) (bs ++ [t]) (l, t.toNat) (E.map fun e => p + e.1) := by
  induction l with
  | nil =>
    refine ⟨[], [], emitsH_of_emits (by simpa [Binary.instrs] using emits_pure), by simp,
      List.Pairwise.nil, fun fuel hf H p _ => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simpa using readsH_of_reads H p (reads_seq_nil k t ht h18)
  | cons i is ih =>
    obtain ⟨b, bs, E₁, e, hb, hE₁, hS₁, rd⟩ := h i List.mem_cons_self
    obtain ⟨bs', E₂, e', hE₂, hS₂, rd'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine ⟨b :: bs ++ bs', E₁ ++ shiftH (bs.length + 1) E₂, ?_, ?_, ?_,
      fun fuel hf H p hw => ?_⟩
    · simpa [Binary.instrs] using emitsH_seq e e'
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hE₁ x hx; simp; omega
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hE₂ y hy; simp; omega
    · exact offSorted_append hS₁ (offSorted_shiftH _ hS₂) fun a ha c hc => by
        obtain ⟨y, hy, rfl⟩ := mem_shiftH hc; have := hE₁ a ha; simp; omega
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
  obtain ⟨bt, et, rt⟩ := rb_blockType_reads ty hty
  obtain ⟨bb, E, eb, hE, hS, rb⟩ := rbh_seq b hb 0x0B rfl (by decide)
  refine ⟨0x02, bt ++ (bb ++ [0x0B]), shiftH (1 + bt.length) E, ?_, rfl, ?_,
    offSorted_shiftH _ hS, fun fuel hf w H p hw => ?_⟩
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
  obtain ⟨bt, et, rt⟩ := rb_blockType_reads ty hty
  obtain ⟨bb, E, eb, hE, hS, rb⟩ := rbh_seq b hb 0x0B rfl (by decide)
  refine ⟨0x03, bt ++ (bb ++ [0x0B]), shiftH (1 + bt.length) E, ?_, rfl, ?_,
    offSorted_shiftH _ hS, fun fuel hf w H p hw => ?_⟩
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
  obtain ⟨bt, et, rt⟩ := rb_blockType_reads ty hty
  cases e with
  | nil =>
    obtain ⟨tb, Et, etb, hEt, hSt, rtb⟩ := rbh_seq t ht 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ (tb ++ [0x0B]), shiftH (1 + bt.length) Et, ?_, rfl, ?_,
      offSorted_shiftH _ hSt, fun fuel hf w H p hw => ?_⟩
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
    obtain ⟨tb, Et, etb, hEt, hSt, rtb⟩ := rbh_seq t ht 0x05 rfl (by decide)
    obtain ⟨eb, Ee, eeb, hEe, hSe, reb⟩ := rbh_seq (x :: xs) he 0x0B rfl (by decide)
    refine ⟨0x04, bt ++ ((tb ++ [0x05]) ++ (eb ++ [0x0B])),
      shiftH (1 + bt.length) Et ++ shiftH (1 + (bt.length + (tb.length + 1))) Ee, ?_, rfl, ?_,
      offSorted_append (offSorted_shiftH _ hSt) (offSorted_shiftH _ hSe) fun a ha c hc => by
        obtain ⟨y, hy, rfl⟩ := mem_shiftH ha; obtain ⟨z, hz, rfl⟩ := mem_shiftH hc
        have := hEt y hy; simp; omega,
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


/-! ## `try_table` -/

theorem readsH_map {α β : Type} {H : Array (Nat × Hints Nat)} {p : Nat} {d : Dec α}
    {g : α → β} {bs : List UInt8} {a : α} {ms : List Nat} (h : ReadsH H p d bs a ms) :
    ReadsH H p (g <$> d) bs (g a) ms := by
  intro c rest hh ho hp hc
  have := h c rest hh ho hp hc
  simp only [StateT.run, Functor.map, StateT.map] at this ⊢
  rw [this]; rfl

theorem coreRB_tryTable (ty : Option (BlockType Spelling.binary))
    (cs : List (Catch Spelling.binary)) (b : List BInstr) (hty : Fits.blockType ty)
    (hl : cs.length < 2 ^ 32) (hcs : ∀ c ∈ cs, Fits.catchClause c) (hb : ∀ i ∈ b, InstrRBH i) :
    CoreRB (.tryTable () ty cs b) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType_reads ty hty
  obtain ⟨bc, ec, rc⟩ := rb_vec Binary.catchClause catchClause id cs "catch clause" hl
    fun c hc => rb_catchClause c (hcs c hc)
  simp only [List.map_id] at rc
  obtain ⟨bb, E, eb, hE, hS, rb⟩ := rbh_seq b hb 0x0B rfl (by decide)
  refine ⟨0x1F, bt ++ (bc ++ (bb ++ [0x0B])), shiftH (1 + (bt.length + bc.length)) E, ?_, rfl,
    ?_, offSorted_shiftH _ hS, fun fuel hf w H p hw => ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x1F)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq (emitsH_of_emits ec) (emitsH_seq eb (emitsH_of_emits (emits_byte 0x0B)))))
    simpa [Binary.instr] using this
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hE y hy; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
    have hpk := pick_entry (E := shiftH (1 + (bt.length + bc.length)) E)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; simp; omega) (by omega) hw
    have hwb : window H.toList (p + 1 + bt.length + bc.length)
        (p + 1 + bt.length + bc.length + bb.length) =
        shiftH (p + 1 + bt.length + bc.length) E := by
      rw [window_sub hw (by omega) (by omega)]
      simp only [shiftH_append, shiftH_shiftH, window_append]
      rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
        window_shiftH_in hE (by omega) (by omega)]
      simp [Nat.add_assoc]
    unfold instr
    refine readsH_congr (readsH_takeHints
      (ms := (shiftH (1 + (bt.length + bc.length)) E).map fun e => p + e.1) hpk fun s => ?_) rfl
      (by rw [ms_entry, List.map_append])
    refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x1F)) ?_) rfl
      (List.nil_append _)
    simp only [UInt8.reduceToNat]
    refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt
      (readsH_of_reads H (p + 1 + bt.length) rc) (readsH_bindAt
        (readsH_body "end" (rb j (by omega) H (p + 1 + bt.length + bc.length) hwb))
        (readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl) rfl) (by omega))
      (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc])

/-! ## Legacy `try` -/

/-- The handlers of a legacy `try` with hints, as the writer emits them after the body: the
first byte is the terminator that ends the body, at hint offset `p`; the handlers are read
from `p + 1`. -/
theorem rbh_handlers (ca : Option (List BInstr))
    (hca : ∀ b, ca = some b → ∀ i ∈ b, InstrRBH i) :
    ∀ (cs : List (Nat × List BInstr)), (∀ q ∈ cs, q.1 < 2 ^ 32 ∧ ∀ i ∈ q.2, InstrRBH i) →
    ∃ t hb E, EmitsH (do Binary.catches cs; tryTail ca) (t :: hb) E ∧
      isTerminator t.toNat = true ∧ t.toNat ≠ 0x18 ∧
      (∀ e ∈ E, 0 < e.1 ∧ e.1 < hb.length + 1) ∧ OffSorted E ∧
      ∀ fuel, 3 * (hb.length + 1) < fuel → ∀ (H : Array (Nat × Hints Nat)) (p : Nat),
        window H.toList (p + 1) (p + 1 + hb.length) = shiftH p E →
        ReadsH H (p + 1) (handlers fuel t.toNat) hb (cs, ca) (E.map fun e => p + e.1)
  | [], _ => by
    cases ca with
    | none =>
      have e0 : Emits (do Binary.catches []; tryTail none) [(0x0B : Nat).toUInt8] := by
        simpa [Binary.catches, tryTail] using emits_byte 0x0B
      refine ⟨0x0B, [], [], emitsH_of_emits e0, rfl, by decide, by simp, List.Pairwise.nil,
        fun fuel hf H p _ => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      unfold handlers
      simpa using readsH_pure H (p + 1)
        (([] : List (Nat × List BInstr)), (none : Option (List BInstr)))
    | some b =>
      obtain ⟨bb, Eb, eb, hEb, hSb, rb⟩ := rbh_seq b (hca b rfl) 0x0B rfl (by decide)
      refine ⟨0x19, bb ++ [0x0B], shiftH 1 Eb, ?_, rfl, by decide, ?_, offSorted_shiftH _ hSb,
        fun fuel hf H p hw => ?_⟩
      · have := emitsH_seq (emitsH_of_emits (emits_byte 0x19)) (emitsH_seq eb
          (emitsH_of_emits (emits_byte 0x0B)))
        simpa [Binary.catches, tryTail] using this
      · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_shiftH hx; have := hEb y hy; simp; omega
      · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hf; omega⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
        have hwb : window H.toList (p + 1) (p + 1 + bb.length) = shiftH (p + 1) Eb := by
          rw [window_sub hw (by omega) (by omega), shiftH_shiftH,
            window_shiftH_in hEb (by omega) (by omega)]
        unfold handlers
        simp only [UInt8.reduceToNat]
        simp
        exact readsH_congr (readsH_map (readsH_body _ (rb j (by omega) H (p + 1) hwb))) rfl
          (by simp [shiftH, Nat.add_assoc])
  | (tag, b) :: cs, h => by
    obtain ⟨htag, hb⟩ := h (tag, b) List.mem_cons_self
    obtain ⟨t', hb', E', e', ht', h18', hE', hS', r'⟩ :=
      rbh_handlers ca hca cs fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨bb, Eb, eb, hEb, hSb, rb⟩ := rbh_seq b hb t' ht' h18'
    refine ⟨0x07, uleb tag ++ (bb ++ t' :: hb'),
      shiftH (1 + (uleb tag).length) Eb ++ shiftH (1 + ((uleb tag).length + bb.length)) E', ?_,
      rfl, by decide, ?_,
      offSorted_append (offSorted_shiftH _ hSb) (offSorted_shiftH _ hS') fun a ha c hc => by
        obtain ⟨y, hy, rfl⟩ := mem_shiftH ha; obtain ⟨z, hz, rfl⟩ := mem_shiftH hc
        have := hEb y hy; have := hE' z hz; simp; omega,
      fun fuel hf H p hw => ?_⟩
    · have := emitsH_seq (emitsH_of_emits (emits_byte 0x07)) (emitsH_seq
        (emitsH_of_emits (emits_u32 "tag index" htag)) (emitsH_seq eb e'))
      simpa [Binary.catches] using this
    · intro z hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hEb y hy; simp; omega
      · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hE' y hy; simp; omega
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.length_append, List.length_cons] at hf hw
      have hw₁ : window H.toList (p + 1 + (uleb tag).length)
          (p + 1 + (uleb tag).length + bb.length) = shiftH (p + 1 + (uleb tag).length) Eb := by
        rw [window_sub hw (by omega) (by omega)]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_in hEb (by omega) (by omega),
          window_shiftH_out (fun x hx => (hE' x hx).2) (Or.inr (by omega))]
        simp [Nat.add_assoc]
      have hw₂ : window H.toList (p + 1 + (uleb tag).length + bb.length + 1)
          (p + 1 + (uleb tag).length + bb.length + 1 + hb'.length) =
          shiftH (p + 1 + (uleb tag).length + bb.length) E' := by
        rw [window_sub hw (by omega) (by omega)]
        simp only [shiftH_append, shiftH_shiftH, window_append]
        rw [window_shiftH_out hEb (Or.inl (by omega)),
          window_shiftH_within (m := 1) (n := hb'.length + 1) (fun x hx => hE' x hx)
            (by omega) (by omega)]
        simp [Nat.add_assoc]
      unfold handlers
      simp only [UInt8.reduceToNat]
      simp
      have hsplit : bb ++ t' :: hb' = (bb ++ [t']) ++ hb' := by simp
      rw [hsplit]
      exact readsH_congr (readsH_bindAt (readsH_of_reads H _ (reads_u32 _ htag))
        (readsH_bindAt (rb k (by omega) H (p + 1 + (uleb tag).length) hw₁)
          (readsH_map (r' k (by omega) H (p + 1 + (uleb tag).length + bb.length) hw₂))
          (by simp; omega)) rfl) rfl (by simp [shiftH, Nat.add_assoc, Function.comp_def])

theorem coreRB_try (ty : Option (BlockType Spelling.binary)) (b : List BInstr)
    (cs : List (Nat × List BInstr)) (ca : Option (List BInstr)) (hty : Fits.blockType ty)
    (hb : ∀ i ∈ b, InstrRBH i) (hcs : ∀ q ∈ cs, q.1 < 2 ^ 32 ∧ ∀ i ∈ q.2, InstrRBH i)
    (hca : ∀ c, ca = some c → ∀ i ∈ c, InstrRBH i) : CoreRB (.try () ty b cs ca) := by
  obtain ⟨bt, et, rt⟩ := rb_blockType_reads ty hty
  obtain ⟨t, hh, Eh, eh, ht, h18, hEh, hSh, rh⟩ := rbh_handlers ca hca cs hcs
  obtain ⟨bb, Eb, eb, hEb, hSb, rb⟩ := rbh_seq b hb t ht h18
  refine ⟨0x06, bt ++ ((bb ++ [t]) ++ hh),
    shiftH (1 + bt.length) Eb ++ shiftH (1 + (bt.length + bb.length)) Eh, ?_, rfl, ?_,
    offSorted_append (offSorted_shiftH _ hSb) (offSorted_shiftH _ hSh) fun a ha c hc => by
      obtain ⟨y, hy, rfl⟩ := mem_shiftH ha; obtain ⟨z, hz, rfl⟩ := mem_shiftH hc
      have := hEb y hy; have := hEh z hz; simp; omega,
    fun fuel hf w H p hw => ?_⟩
  · have := emitsH_seq (emitsH_of_emits (emits_byte 0x06)) (emitsH_seq (emitsH_of_emits et)
      (emitsH_seq eb eh))
    unfold Binary.instr
    cases ca <;> simpa [tryTail] using this
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hEb y hy; simp; omega
    · obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; have := hEh y hy; simp; omega
  · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf hw
    have hpk := pick_entry (E := shiftH (1 + bt.length) Eb ++
        shiftH (1 + (bt.length + bb.length)) Eh)
      (fun z hz => by
        simp only [List.mem_append] at hz
        rcases hz with hz | hz <;> (obtain ⟨y, hy, rfl⟩ := mem_shiftH hz; simp; omega))
      (by omega) hw
    have hwb : window H.toList (p + 1 + bt.length) (p + 1 + bt.length + bb.length) =
        shiftH (p + 1 + bt.length) Eb := by
      rw [window_sub hw (by omega) (by omega)]
      simp only [shiftH_append, shiftH_shiftH, window_append]
      rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
        window_shiftH_in hEb (by omega) (by omega),
        window_shiftH_out (fun x hx => (hEh x hx).2) (Or.inr (by omega))]
      simp [Nat.add_assoc]
    have hwh : window H.toList (p + 1 + bt.length + bb.length + 1)
        (p + 1 + bt.length + bb.length + 1 + hh.length) =
        shiftH (p + 1 + bt.length + bb.length) Eh := by
      rw [window_sub hw (by omega) (by omega)]
      simp only [shiftH_append, shiftH_shiftH, window_append]
      rw [window_shiftH_out (entryOpt_lt w) (Or.inl (by omega)),
        window_shiftH_out hEb (Or.inl (by omega)),
        window_shiftH_within (m := 1) (n := hh.length + 1) (fun x hx => hEh x hx)
          (by omega) (by omega)]
      simp [Nat.add_assoc]
    unfold instr
    refine readsH_congr (readsH_takeHints
      (ms := (shiftH (1 + bt.length) Eb ++ shiftH (1 + (bt.length + bb.length)) Eh).map
        fun e => p + e.1) hpk fun s => ?_) rfl
      (by rw [ms_entry]; simp only [List.map_append])
    refine readsH_congr (readsH_bind (readsH_of_reads H p (reads_readByte _ 0x06)) ?_) rfl
      (List.nil_append _)
    simp only [UInt8.reduceToNat]
    refine readsH_congr (readsH_bindAt (readsH_of_reads H _ rt) (readsH_bindAt
      (rb k (by omega) H (p + 1 + bt.length) hwb) (readsH_bindAt
        (rh k (by omega) H (p + 1 + bt.length + bb.length) hwh)
        (readsH_bindAt (readsH_pure H _ _) (readsH_pure H _ _) rfl) rfl) (by simp; omega))
      (by simp)) (by simp) (by simp [shiftH, Nat.add_assoc, Function.comp_def])

/-! ## The hinted fragment -/

mutual
/-- Instruction readback with hints on the hinted fragment. -/
theorem rbh_instr : ∀ {i : BInstr}, HFits.instr i → InstrRBH i
  | _, .wrap h hj => instrRBH_hinted h (rbh_core hj)
  | _, .bare hj => instrRBH_of_core (rbh_core hj)
theorem rbh_core : ∀ {j : BInstr}, HFits.core j → CoreRB j
  | _, .leaf hf hs => coreRB_leaf (rb_leaf_fits _ hf hs)
  | _, .block hty hb => coreRB_block _ _ hty (rbh_instrs hb)
  | _, .loop hty hb => coreRB_loop _ _ hty (rbh_instrs hb)
  | _, .if hty ht he => coreRB_if _ _ _ hty (rbh_instrs ht) (rbh_instrs he)
  | _, .tryTable hty hl hcs hb => coreRB_tryTable _ _ _ hty hl hcs (rbh_instrs hb)
  | _, .try hty hb hcs hca =>
      coreRB_try _ _ _ _ hty (rbh_instrs hb) (rbh_handlers_fits hcs) (rbh_catchAll_fits hca)
theorem rbh_instrs : ∀ {l : List BInstr}, HFits.instrs l → ∀ i ∈ l, InstrRBH i
  | _, .nil => by simp
  | _, .cons hi hl => fun j hj =>
      match List.mem_cons.mp hj with
      | .inl h => h ▸ rbh_instr hi
      | .inr h => rbh_instrs hl j h
theorem rbh_handlers_fits : ∀ {cs : List (Nat × List BInstr)}, HFits.handlers cs →
    ∀ q ∈ cs, q.1 < 2 ^ 32 ∧ ∀ i ∈ q.2, InstrRBH i
  | _, .nil => by simp
  | _, .cons ht hb hcs => fun q hq =>
      match List.mem_cons.mp hq with
      | .inl h => h ▸ ⟨ht, rbh_instrs hb⟩
      | .inr h => rbh_handlers_fits hcs q h
theorem rbh_catchAll_fits : ∀ {ca : Option (List BInstr)}, HFits.catchAll ca →
    ∀ c, ca = some c → ∀ i ∈ c, InstrRBH i
  | _, .none => by simp
  | _, .some hb => fun c hc => by cases hc; exact rbh_instrs hb
end

/-! ## Expressions -/

/-- An expression of the hinted fragment: the writer's bytes and hint table are read back by
`expr`, which matches the offset of every hint. -/
theorem rbh_expr (e : List BInstr) (hf : HFits.instrs e) :
    ∃ bs E, EmitsH (Binary.expr e) bs E ∧ (∀ x ∈ E, x.1 < bs.length) ∧ OffSorted E ∧
      ∀ (H : Array (Nat × Hints Nat)) (p : Nat), window H.toList p (p + bs.length) = shiftH p E →
        ReadsH H p expr bs e (E.map fun x => p + x.1) := by
  obtain ⟨b, E, eb, hE, hS, rb⟩ := rbh_seq e (rbh_instrs hf) 0x0B rfl (by decide)
  refine ⟨b ++ [0x0B], E, by simpa [Binary.expr] using emitsH_seq eb (emitsH_of_emits
    (emits_byte 0x0B)), fun x hx => by have := hE x hx; simp; omega, hS, fun H p hw => ?_⟩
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

theorem pick_ne_nil_of_mem {L : List (Nat × Hints Nat)} {x : Nat × Hints Nat} (hx : x ∈ L) :
    pick x.1 L ≠ [] := by
  simp only [pick, hintsAt, ne_eq, List.filterMap_eq_nil_iff, not_forall]
  exact ⟨x, hx, by simp⟩

theorem exists_of_pick_ne_nil {L : List (Nat × Hints Nat)} {off : Nat} (h : pick off L ≠ []) :
    ∃ y ∈ L, y.1 = off := by
  simp only [pick, hintsAt, ne_eq, List.filterMap_eq_nil_iff, not_forall] at h
  obtain ⟨⟨o, x⟩, hy, hs⟩ := h
  by_cases ho : o = off
  · exact ⟨(o, x), hy, ho⟩
  · simp [ho] at hs

/-- **Readback with any agreeing hint table.** An expression of the hinted fragment decodes
from its writer bytes, at origin `k`, with any hint table that agrees offset by offset
(`pick`) with the writer's table moved `k` bytes on. The table's order does not matter: see
`pick_perm` for permutations of tables with distinct offsets. -/
theorem exprOf_expr_hints_agree (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) (k : Nat) {H : Array (Nat × Hints Nat)}
    (hH : ∀ off, pick off H.toList = pick off (shiftH k o.hints.toList)) :
    exprOf ⟨o.bytes⟩ H k = .ok e := by
  obtain ⟨bs, E, eb, hE, -, rb⟩ := rbh_expr e hf
  have ho := eb {}
  rw [h] at ho
  cases ho
  simp only [List.size_toArray, List.length_nil, shiftH_zero, Array.empty_append] at *
  have hw : window (shiftH k E).toArray.toList k (k + bs.length) = shiftH k E := by
    simpa using window_shiftH_in (q := k) hE (Nat.le_refl _) (Nat.le_refl _)
  have hrd := rb (shiftH k E).toArray k hw
    { bytes := ⟨bs.toArray⟩, hints := H, origin := k } [] (by simpa using hH) (by simp)
    (by simp) (by simp [Cursor.rest])
  have hck := checkHints_ok (Cursor.mk ⟨bs.toArray⟩ bs.length k H
    (E.map fun x => k + x.1).toArray) (fun x hx => by
      have hn := pick_ne_nil_of_mem hx
      rw [hH] at hn
      obtain ⟨y, hy, hyx⟩ := exists_of_pick_ne_nil hn
      obtain ⟨y', hy', rfl⟩ := mem_shiftH hy
      exact List.mem_map.mpr ⟨y', hy', hyx⟩)
  simp only [StateT.run] at hrd hck
  simp [exprOf, run, StateT.run, bind, StateT.bind, Except.bind, hrd, pure, StateT.pure,
    Except.pure, ByteArray.size]
  rw [hck]; simp

/-- An expression of the hinted fragment decodes from its writer bytes with the writer's own
hint table: `exprOf` rebuilds every `hinted` node and leaves no hint unmatched. -/
theorem exprOf_expr_hints (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ o.hints = .ok e :=
  exprOf_expr_hints_agree e hf h 0 (fun _ => by simp)

/-- The writer's hint table for an expression of the hinted fragment has strictly
increasing offsets, all inside the expression's bytes. -/
theorem expr_hints_sorted (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) :
    OffSorted o.hints.toList ∧ ∀ x ∈ o.hints.toList, x.1 < o.bytes.size := by
  obtain ⟨bs, E, eb, hE, hS, -⟩ := rbh_expr e hf
  have ho := eb {}
  rw [h] at ho
  cases ho
  simp only [List.size_toArray, List.length_nil, shiftH_zero, Array.empty_append] at *
  exact ⟨by simpa using hS, by simpa using hE⟩

/-- Permuting a table whose offsets are distinct leaves every `pick` unchanged. -/
theorem pick_perm {L L' : List (Nat × Hints Nat)} (hp : L.Perm L') (hd : (L.map (·.1)).Nodup)
    (off : Nat) : pick off L = pick off L' := by
  have hpp : (pick off L).Perm (pick off L') := hp.filterMap _
  have hle : ∀ M : List (Nat × Hints Nat), (M.map (·.1)).Nodup → (pick off M).length ≤ 1 := by
    intro M hM
    induction M with
    | nil => simp [pick, hintsAt]
    | cons x M ih =>
      obtain ⟨o, h⟩ := x
      simp only [List.map_cons, List.nodup_cons] at hM
      by_cases ho : o = off
      · subst ho
        have : pick o M = [] := pick_out fun y hy hyo =>
          hM.1 (List.mem_map.mpr ⟨y, hy, hyo⟩)
        have e : pick o ((o, h) :: M) = h :: pick o M := by simp [pick, hintsAt]
        rw [e, this]; simp
      · simpa [pick, hintsAt, ho] using ih hM.2
  have h1 := hle L hd
  have h2 : (pick off L').length ≤ 1 := hpp.length_eq ▸ h1
  match hx : pick off L, hy : pick off L' with
  | [], [] => rfl
  | [a], [b] => rw [hx, hy] at hpp; simpa using hpp
  | [], _ :: _ => rw [hx, hy] at hpp; exact absurd hpp.length_eq (by simp)
  | _ :: _, [] => rw [hx, hy] at hpp; exact absurd hpp.length_eq (by simp)
  | _ :: _ :: _, _ => rw [hx] at h1; simp at h1
  | [_], _ :: _ :: _ => rw [hy] at h2; simp at h2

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
  | .tryTable _ ty cs b, n, hf => by
      obtain ⟨hty, hl, hcs, hb⟩ : Fits.blockType ty ∧ cs.length < 2 ^ 32 ∧
          (∀ c ∈ cs, Fits.catchClause c) ∧ Fits.instrs b := hf
      simp only [attachInstr]
      exact hfits_wrap hs n (.tryTable hty hl hcs (hfits_attach_list hs b (n + 1) hb))
  | .try _ ty b cs ca, n, hf => by
      obtain ⟨hty, hb, hcs, hca⟩ : Fits.blockType ty ∧ Fits.instrs b ∧ Fits.handlers cs ∧
          Fits.catchAll ca := hf
      simp only [attachInstr]
      exact hfits_wrap hs n (.try hty (hfits_attach_list hs b (n + 1) hb)
        (hfits_attach_catches hs cs _ hcs) (hfits_attach_opt hs ca _ hca))
  | .hinted .., _, hf => by simp [Fits.instr] at hf
  | .resume .., n, hf | .resumeThrow .., n, hf | .resumeThrowRef .., n, hf | .brOnCast .., n, hf
  | .brOnCastFail .., n, hf | .brOnCastDescEq .., n, hf | .brOnCastDescEqFail .., n, hf | .select .., n, hf
  | .load .., n, hf | .loadS .., n, hf | .store .., n, hf | .storeS .., n, hf | .atomic .., n, hf
  | .atomicFence .., n, hf | .refNull .., n, hf | .refTest .., n, hf | .refCast .., n, hf
  | .refCastDescEq .., n, hf | .const .., n, hf | .binOp .., n, hf | .unOp .., n, hf | .vecConst .., n, hf
  | .vecUnOp .., n, hf | .vecBinOp .., n, hf | .vecTest .., n, hf | .vecShift .., n, hf | .vecBitmask .., n, hf
  | .vecTernOp .., n, hf | .vecBitselect .., n, hf | .vecLoad .., n, hf | .vecStore .., n, hf
  | .vecLoadLane .., n, hf | .vecStoreLane .., n, hf | .vecLoadSplat .., n, hf | .vecExtract .., n, hf
  | .vecReplace .., n, hf | .vecSplat .., n, hf | .vecShuffle .., n, hf | .unreachable .., n, hf
  | .nop .., n, hf | .throw .., n, hf | .throwRef .., n, hf | .contNew .., n, hf | .contBind .., n, hf
  | .suspend .., n, hf | .switch .., n, hf | .br .., n, hf | .brIf .., n, hf | .brTable .., n, hf
  | .brOnNull .., n, hf | .brOnNonNull .., n, hf | .return .., n, hf | .call .., n, hf | .callRef .., n, hf
  | .callIndirect .., n, hf | .returnCall .., n, hf | .returnCallRef .., n, hf
  | .returnCallIndirect .., n, hf | .drop .., n, hf | .localGet .., n, hf | .localSet .., n, hf
  | .localTee .., n, hf | .globalGet .., n, hf | .globalSet .., n, hf | .memorySize .., n, hf
  | .memoryGrow .., n, hf | .memoryFill .., n, hf | .memoryCopy .., n, hf | .memoryInit .., n, hf
  | .dataDrop .., n, hf | .tableGet .., n, hf | .tableSet .., n, hf | .tableSize .., n, hf
  | .tableGrow .., n, hf | .tableFill .., n, hf | .tableCopy .., n, hf | .tableInit .., n, hf
  | .elemDrop .., n, hf | .refFunc .., n, hf | .refIsNull .., n, hf | .refAsNonNull .., n, hf | .refEq .., n, hf
  | .refGetDesc .., n, hf | .structNew .., n, hf | .structNewDefault .., n, hf | .structNewDesc .., n, hf
  | .structNewDefaultDesc .., n, hf | .structGet .., n, hf | .structSet .., n, hf | .arrayNew .., n, hf
  | .arrayNewDefault .., n, hf | .arrayNewFixed .., n, hf | .arrayNewData .., n, hf | .arrayNewElem .., n, hf
  | .arrayGet .., n, hf | .arraySet .., n, hf | .arrayLen .., n, hf | .arrayFill .., n, hf
  | .arrayCopy .., n, hf | .arrayInitData .., n, hf | .arrayInitElem .., n, hf | .refI31 .., n, hf
  | .i31Get .., n, hf | .add128 .., n, hf | .sub128 .., n, hf | .mulWide .., n, hf | .i32WrapI64 .., n, hf
  | .i64ExtendI32 .., n, hf | .f32DemoteF64 .., n, hf | .f64PromoteF32 .., n, hf
  | .externConvertAny .., n, hf | .anyConvertExtern .., n, hf =>
      by
        simp only [attachInstr]
        exact hfits_wrap hs n (.leaf hf rfl)
theorem hfits_attach_list (hs : List (Nat × Hints Nat)) :
    ∀ (l : List BInstr) (n : Nat), Fits.instrs l → HFits.instrs (attachList hs l n).1
  | [], _, _ => by simp only [attachList]; exact .nil
  | i :: is, n, hf => by
      have hf' : Fits.instr i ∧ Fits.instrs is := hf
      simp only [attachList]
      exact .cons (hfits_attach_instr hs i n hf'.1) (hfits_attach_list hs is _ hf'.2)
theorem hfits_attach_catches (hs : List (Nat × Hints Nat)) :
    ∀ (cs : List (Nat × List BInstr)) (n : Nat), Fits.handlers cs →
      HFits.handlers (attachCatches hs cs n).1
  | [], _, _ => by simp only [attachCatches]; exact .nil
  | (t, b) :: cs, n, hf => by
      have hf' : t < 2 ^ 32 ∧ Fits.instrs b ∧ Fits.handlers cs := hf
      simp only [attachCatches]
      exact .cons hf'.1 (hfits_attach_list hs b n hf'.2.1) (hfits_attach_catches hs cs _ hf'.2.2)
theorem hfits_attach_opt (hs : List (Nat × Hints Nat)) :
    ∀ (ca : Option (List BInstr)) (n : Nat), Fits.catchAll ca → HFits.catchAll (attachOpt hs ca n).1
  | none, _, _ => by simp only [attachOpt]; exact .none
  | some b, n, hf => by
      have hf' : Fits.instrs b := hf
      simp only [attachOpt]
      exact .some (hfits_attach_list hs b n hf')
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
  | .tryTable _ ty cs b, hf => by
      obtain ⟨_, _, _, hb⟩ : Fits.blockType ty ∧ cs.length < 2 ^ 32 ∧
          (∀ c ∈ cs, Fits.catchClause c) ∧ Fits.instrs b := hf
      simp only [HintFree.instr]; exact fits_hintFree_list b hb
  | .try _ ty b cs ca, hf => by
      obtain ⟨_, hb, hcs, hca⟩ : Fits.blockType ty ∧ Fits.instrs b ∧ Fits.handlers cs ∧
          Fits.catchAll ca := hf
      simp only [HintFree.instr, fits_hintFree_list b hb, fits_hintFree_catches cs hcs,
        fits_hintFree_opt ca hca, Bool.and_self]
  | .hinted .., hf => by simp [Fits.instr] at hf
  | .resume .., hf | .resumeThrow .., hf | .resumeThrowRef .., hf | .brOnCast .., hf
  | .brOnCastFail .., hf | .brOnCastDescEq .., hf | .brOnCastDescEqFail .., hf | .select .., hf
  | .load .., hf | .loadS .., hf | .store .., hf | .storeS .., hf | .atomic .., hf
  | .atomicFence .., hf | .refNull .., hf | .refTest .., hf | .refCast .., hf
  | .refCastDescEq .., hf | .const .., hf | .binOp .., hf | .unOp .., hf | .vecConst .., hf
  | .vecUnOp .., hf | .vecBinOp .., hf | .vecTest .., hf | .vecShift .., hf | .vecBitmask .., hf
  | .vecTernOp .., hf | .vecBitselect .., hf | .vecLoad .., hf | .vecStore .., hf
  | .vecLoadLane .., hf | .vecStoreLane .., hf | .vecLoadSplat .., hf | .vecExtract .., hf
  | .vecReplace .., hf | .vecSplat .., hf | .vecShuffle .., hf | .unreachable .., hf
  | .nop .., hf | .throw .., hf | .throwRef .., hf | .contNew .., hf | .contBind .., hf
  | .suspend .., hf | .switch .., hf | .br .., hf | .brIf .., hf | .brTable .., hf
  | .brOnNull .., hf | .brOnNonNull .., hf | .return .., hf | .call .., hf | .callRef .., hf
  | .callIndirect .., hf | .returnCall .., hf | .returnCallRef .., hf
  | .returnCallIndirect .., hf | .drop .., hf | .localGet .., hf | .localSet .., hf
  | .localTee .., hf | .globalGet .., hf | .globalSet .., hf | .memorySize .., hf
  | .memoryGrow .., hf | .memoryFill .., hf | .memoryCopy .., hf | .memoryInit .., hf
  | .dataDrop .., hf | .tableGet .., hf | .tableSet .., hf | .tableSize .., hf
  | .tableGrow .., hf | .tableFill .., hf | .tableCopy .., hf | .tableInit .., hf
  | .elemDrop .., hf | .refFunc .., hf | .refIsNull .., hf | .refAsNonNull .., hf | .refEq .., hf
  | .refGetDesc .., hf | .structNew .., hf | .structNewDefault .., hf | .structNewDesc .., hf
  | .structNewDefaultDesc .., hf | .structGet .., hf | .structSet .., hf | .arrayNew .., hf
  | .arrayNewDefault .., hf | .arrayNewFixed .., hf | .arrayNewData .., hf | .arrayNewElem .., hf
  | .arrayGet .., hf | .arraySet .., hf | .arrayLen .., hf | .arrayFill .., hf
  | .arrayCopy .., hf | .arrayInitData .., hf | .arrayInitElem .., hf | .refI31 .., hf
  | .i31Get .., hf | .add128 .., hf | .sub128 .., hf | .mulWide .., hf | .i32WrapI64 .., hf
  | .i64ExtendI32 .., hf | .f32DemoteF64 .., hf | .f64PromoteF32 .., hf
  | .externConvertAny .., hf | .anyConvertExtern .., hf =>
      by simp [HintFree.instr]
theorem fits_hintFree_list : ∀ (l : List BInstr), Fits.instrs l → HintFree.list l = true
  | [], _ => rfl
  | i :: is, hf => by
      have hf' : Fits.instr i ∧ Fits.instrs is := hf
      simp only [HintFree.list, fits_hintFree_instr i hf'.1, fits_hintFree_list is hf'.2,
        Bool.and_self]
theorem fits_hintFree_catches : ∀ (cs : List (Nat × List BInstr)), Fits.handlers cs →
    HintFree.catches cs = true
  | [], _ => rfl
  | (t, b) :: cs, hf => by
      have hf' : t < 2 ^ 32 ∧ Fits.instrs b ∧ Fits.handlers cs := hf
      simp only [HintFree.catches, fits_hintFree_list b hf'.2.1, fits_hintFree_catches cs hf'.2.2,
        Bool.and_self]
theorem fits_hintFree_opt : ∀ (ca : Option (List BInstr)), Fits.catchAll ca →
    HintFree.opt ca = true
  | none, _ => rfl
  | some b, hf => by
      have hf' : Fits.instrs b := hf
      simp only [HintFree.opt]; exact fits_hintFree_list b hf'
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

/-- The writer's hint table for a body with hints attached by ordinal has strictly
increasing offsets, all inside the body's bytes. -/
theorem attachHints_hints_sorted {hs : List (Nat × Hints Nat)} {b b' : List BInstr}
    (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) :
    OffSorted o.hints.toList ∧ ∀ x ∈ o.hints.toList, x.1 < o.bytes.size :=
  expr_hints_sorted b' (hfits_attachHints hb h) ho

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

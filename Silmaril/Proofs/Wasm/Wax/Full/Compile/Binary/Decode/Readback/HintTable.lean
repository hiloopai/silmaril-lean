module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Metadata

@[expose] public section

/-! # Readback of the code-metadata sections into a `HintTable`

1. **Section content.** `hintSection` reads back the writer's `hintSectionContent`
   (`rb_hintSection`).
2. **`HintTable.add`.** It replaces the hint of one (function, offset) and keeps the other
   lookups (`look_add`, `hintsAt_add`), the distinct function keys and per-function offsets
   (`add_keys_nodup`, `add_offsets_nodup`).
3. **One section.** On entries with distinct offsets and well-formed payloads,
   `HintTable.read` is a fold of `add`s (`read_branch`, `read_freq`, `read_targets`) or of
   priority appends (`read_priority`). The writer's payloads are such (`payloadValue_targets`,
   `payloadValue_priority`), and the fold is `codeHintStep` (`read_codeHintSection`).
4. **The table.** The four steps from `{}` (`writerTable`) rebuild each nonempty hint field
   by field (`look_codeHintStep`, `hintUpd_three`), keep the flags empty, and append the
   priorities (`writerTable_spec`, `readHintSections_codeHints`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## The section content -/

theorem rb_hintEntry (o : Nat) (p : List UInt8) (ho : o < 2 ^ 32) (hp : p.length < 2 ^ 32) :
    ∃ bs, Emits (do Binary.u32 o "offset"; Binary.u32 p.length "payload size"; Binary.bytes p) bs ∧
      Reads (do
        let o ← u32 "offset"
        let n ← u32 "payload size"
        return (o, ← readBytes n "payload")) bs (o, (⟨p.toArray⟩ : ByteArray)) := by
  refine ⟨uleb o ++ (uleb p.length ++ (p ++ [])), ?_, ?_⟩
  · simpa using emits_seq (emits_u32 _ ho) (emits_seq (emits_u32 _ hp) (emits_bytes p))
  · refine reads_bind (reads_u32 _ ho) (reads_bind (reads_u32 _ hp) ?_)
    exact reads_bind (reads_readBytes _ p) (reads_pure _)

theorem rb_hintSection (es : Binary.HintEntries) (hf : Fits.hintEntries es) :
    ∃ bs, Emits (hintSectionContent es) bs ∧ Reads hintSection bs (Norm.hintEntries es) := by
  obtain ⟨hl, he⟩ := hf
  refine rb_vec _ _ _ es _ hl fun x hx => ?_
  obtain ⟨hx1, hx2, hx3⟩ := he x hx
  obtain ⟨b, e, r⟩ := rb_vec _ _ (fun (op : Nat × List UInt8) => (op.1, (⟨op.2.toArray⟩ : ByteArray)))
    x.2 "hint" hx2 fun y hy => rb_hintEntry y.1 y.2 (hx3 y hy).1 (hx3 y hy).2
  refine ⟨uleb x.1 ++ b, emits_seq (emits_u32 _ hx1) e, ?_⟩
  exact reads_bind (reads_u32 _ hx1) (reads_map_eq r rfl)


/-! ## `HintTable.add` -/

theorem find?_filter_key {α : Type} (l : List (Nat × α)) (f f' : Nat) :
    (l.filter (·.1 != f)).find? (·.1 == f') = if f' = f then none else l.find? (·.1 == f') := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x.1 = f
    · have : (x.1 != f) = false := by simp [hx]
      rw [List.filter_cons_of_neg (by simp [this]), ih]
      by_cases h : f' = f
      · simp [h]
      · simp [h, hx, Ne.symm h]
    · rw [List.filter_cons_of_pos (by simpa using hx), List.find?_cons, List.find?_cons, ih]
      by_cases h : f' = f
      · subst h; split <;> simp_all
      · simp [h]

theorem hintsOf_add (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat) (f' : Nat) :
    (t.add f o g).hintsOf f' = if f' = f then
      (t.hintsOf f).filter (·.1 != o) ++ [(o, g ((t.look f o).getD {}))] else t.hintsOf f' := by
  simp only [HintTable.hintsOf, HintTable.add, HintTable.look, List.find?_append,
    find?_filter_key]
  by_cases h : f' = f
  · simp [h]
  · simp [h, Ne.symm h]

theorem look_add (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat) (f' off : Nat) :
    (t.add f o g).look f' off =
      if f' = f ∧ off = o then some (g ((t.look f o).getD {})) else t.look f' off := by
  by_cases h : f' = f
  · subst h
    simp only [HintTable.look, hintsOf_add, ↓reduceIte, List.find?_append, find?_filter_key]
    by_cases ho : off = o
    · simp [ho]
    · simp [ho, Ne.symm ho]
  · simp [HintTable.look, hintsOf_add, h]

theorem hintsAt_filter_key (hs : List (Nat × Hints Nat)) (o off : Nat) :
    hintsAt off (hs.filter (·.1 != o)) = if off = o then [] else hintsAt off hs := by
  induction hs with
  | nil => simp [hintsAt]
  | cons x hs ih =>
    simp only [hintsAt] at ih ⊢
    by_cases hx : x.1 = o
    · rw [List.filter_cons_of_neg (by simp [hx]), ih]
      by_cases h : off = o
      · simp [h]
      · simp [h, hx, Ne.symm h]
    · rw [List.filter_cons_of_pos (by simpa using hx), List.filterMap_cons, List.filterMap_cons, ih]
      by_cases h : off = o
      · subst h; simp [hx]
      · simp [h]

/-- `add` changes the hints of `f` at `o` only. -/
theorem hintsAt_add (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat) (f' off : Nat) :
    hintsAt off ((t.add f o g).hintsOf f') = if f' = f ∧ off = o then
      [g ((t.look f o).getD {})] else hintsAt off (t.hintsOf f') := by
  by_cases h : f' = f
  · subst h
    simp only [hintsOf_add, ↓reduceIte, true_and]
    rw [hintsAt, List.filterMap_append, ← hintsAt, hintsAt_filter_key]
    by_cases ho : off = o
    · simp [ho]
    · simp [ho, Ne.symm ho]
  · simp [hintsOf_add, h]

theorem nodup_keys_filter_append {α : Type} (l : List (Nat × α)) (k : Nat) (a : α)
    (h : (l.map (·.1)).Nodup) : ((l.filter (·.1 != k) ++ [(k, a)]).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨(List.Sublist.map _ (List.filter_sublist)).nodup h, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hx
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
  obtain ⟨p, ⟨_, hp⟩, rfl⟩ := hx
  subst hy; exact hp

/-- `add` keeps the function keys of a table distinct. -/
theorem add_keys_nodup (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat)
    (h : (t.hints.map (·.1)).Nodup) : ((t.add f o g).hints.map (·.1)).Nodup :=
  nodup_keys_filter_append _ _ _ h

/-- `add` keeps the offsets of each function distinct. -/
theorem add_offsets_nodup (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat)
    (h : ∀ f', ((t.hintsOf f').map (·.1)).Nodup) (f' : Nat) :
    (((t.add f o g).hintsOf f').map (·.1)).Nodup := by
  rw [hintsOf_add]
  split
  · exact nodup_keys_filter_append _ _ _ (h f)
  · exact h f'

/-- The function keys of `add` are those of the table and `f`. -/
theorem add_keys (t : HintTable) (f o : Nat) (g : Hints Nat → Hints Nat) (k : Nat)
    (hk : k ∈ (t.add f o g).hints.map (·.1)) : k ∈ t.hints.map (·.1) ∨ k = f := by
  simp only [HintTable.add, List.map_append, List.mem_append, List.mem_map, List.mem_filter,
    List.map_cons, List.map_nil, List.mem_singleton] at hk
  rcases hk with ⟨p, ⟨hp, _⟩, rfl⟩ | rfl
  · exact Or.inl (List.mem_map_of_mem hp)
  · exact Or.inr rfl

/-- With distinct offsets, the hints at an offset are the lookup's. -/
theorem hintsAt_of_nodup (hs : List (Nat × Hints Nat)) (h : (hs.map (·.1)).Nodup) (off : Nat) :
    hintsAt off hs = ((hs.find? (·.1 == off)).map (·.2)).toList := by
  induction hs with
  | nil => simp [hintsAt]
  | cons x hs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [hintsAt] at ih ⊢
    rw [List.filterMap_cons, List.find?_cons, ih h.2]
    by_cases hx : x.1 = off
    · subst hx
      have : hs.find? (·.1 == x.1) = none := by
        rw [List.find?_eq_none]; intro y hy
        have : y.1 ≠ x.1 := fun e => h.1 (by rw [← e]; exact List.mem_map_of_mem hy)
        simpa using this
      simp [this]
    · have : (x.1 == off) = false := by simpa using hx
      simp [hx, this]

/-! ## Loops -/

theorem forIn_list_yield_ok {α β ε : Type} (body : α → β → Except ε (ForInStep β)) (g : β → α → β) :
    ∀ (l : List α), (∀ x ∈ l, ∀ b, body x b = .ok (.yield (g b x))) →
      ∀ b, forIn l b body = .ok (l.foldl g b) := by
  intro l
  induction l with
  | nil => intro _ b; rfl
  | cons x l ih =>
    intro h b
    rw [List.forIn_cons, h x List.mem_cons_self b]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem eraseDups_eq_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.2, eraseDups_eq_of_nodup h.2]
    intro b hb
    have : b ≠ a := fun e => h.1 (e ▸ hb)
    simpa using this

/-! ## Reading one section -/

/-- Merge every entry of a section into the table, with `U payload` at each (function,
offset). -/
def foldHints (U : ByteArray → Hints Nat → Hints Nat) (es : List (Nat × List (Nat × ByteArray)))
    (t : HintTable) : HintTable :=
  es.foldl (fun t x => x.2.foldl (fun t y => t.add x.1 y.1 (U y.2)) t) t

theorem read_branch (t : HintTable) (base : Nat) (p : ByteArray)
    (es : List (Nat × List (Nat × ByteArray))) (hr : runPayload hintSection 0 base p = .ok es)
    (hd : ∀ x ∈ es, (x.2.map (·.1)).Nodup)
    (hp : ∀ x ∈ es, ∀ y ∈ x.2, y.2.size = 1 ∧ y.2[0]!.toNat ≤ 1) :
    t.read "metadata.code.branch_hint" base p =
      .ok (foldHints (fun p h => { h with branch := some (decide (p[0]!.toNat ≠ 0)) }) es t) := by
  simp only [HintTable.read, hr]
  rw [except_ok_bind]
  rw [forIn_list_yield_ok _ (fun t x => x.2.foldl (fun t y => t.add x.1 y.1
    (fun h => { h with branch := some (decide (y.2[0]!.toNat ≠ 0)) })) t) es ?_ t]
  · rfl
  intro x hx b
  simp only [eraseDups_eq_of_nodup (hd x hx), beq_self_eq_true, ↓reduceIte]
  rw [forIn_list_yield_ok _ (fun t y => t.add x.1 y.1
    (fun h => { h with branch := some (decide (y.2[0]!.toNat ≠ 0)) })) x.2 ?_ b]
  · rfl
  intro y hy b
  obtain ⟨h1, h2⟩ := hp x hx y hy
  simp [h1] at h2
  simp [h1, Nat.not_lt.2 h2]
  rfl

theorem read_freq (t : HintTable) (base : Nat) (p : ByteArray)
    (es : List (Nat × List (Nat × ByteArray))) (hr : runPayload hintSection 0 base p = .ok es)
    (hd : ∀ x ∈ es, (x.2.map (·.1)).Nodup) (hp : ∀ x ∈ es, ∀ y ∈ x.2, y.2.size = 1) :
    t.read "metadata.code.instr_freq" base p =
      .ok (foldHints (fun p h => { h with freq := some p[0]!.toNat }) es t) := by
  simp only [HintTable.read, hr]
  rw [except_ok_bind]
  rw [forIn_list_yield_ok _ (fun t x => x.2.foldl (fun t y => t.add x.1 y.1
    (fun h => { h with freq := some y.2[0]!.toNat })) t) es ?_ t]
  · rfl
  intro x hx b
  simp only [eraseDups_eq_of_nodup (hd x hx), beq_self_eq_true, ↓reduceIte]
  rw [forIn_list_yield_ok _ (fun t y => t.add x.1 y.1
    (fun h => { h with freq := some y.2[0]!.toNat })) x.2 ?_ b]
  · rfl
  intro y hy b
  have h1 := hp x hx y hy
  simp [h1]
  rfl

/-- The `call_targets` list of a payload (empty if it does not decode). -/
def targetsOf (p : ByteArray) : List (Nat × Nat) :=
  match payloadValue callTargets "metadata.code.call_targets" p with
  | .ok (l, _) => l
  | .error _ => []

theorem read_targets (t : HintTable) (base : Nat) (p : ByteArray)
    (es : List (Nat × List (Nat × ByteArray))) (hr : runPayload hintSection 0 base p = .ok es)
    (hd : ∀ x ∈ es, (x.2.map (·.1)).Nodup)
    (hp : ∀ x ∈ es, ∀ y ∈ x.2, ∃ l b,
      payloadValue callTargets "metadata.code.call_targets" y.2 = .ok (l, b)) :
    t.read "metadata.code.call_targets" base p =
      .ok (foldHints (fun p h => { h with targets := some (targetsOf p) }) es t) := by
  simp only [HintTable.read, hr]
  rw [except_ok_bind]
  rw [forIn_list_yield_ok _ (fun t x => x.2.foldl (fun t y => t.add x.1 y.1
    (fun h => { h with targets := some (targetsOf y.2) })) t) es ?_ t]
  · rfl
  intro x hx b
  simp only [eraseDups_eq_of_nodup (hd x hx), beq_self_eq_true, ↓reduceIte]
  rw [forIn_list_yield_ok _ (fun t y => t.add x.1 y.1
    (fun h => { h with targets := some (targetsOf y.2) })) x.2 ?_ b]
  · rfl
  intro y hy b
  obtain ⟨l, c, h1⟩ := hp x hx y hy
  have e : targetsOf y.2 = l := by simp [targetsOf, h1]
  simp [h1, e]
  rfl

/-- The compilation priority of a payload (`compilation := 0` if it does not decode). -/
def priorityOf (p : ByteArray) : Priority :=
  match payloadValue priority "metadata.code.compilation_priority" p with
  | .ok (pr, _) => pr
  | .error _ => { compilation := 0 }

/-- Append every entry's priority to the table. -/
def foldPriorities (es : List (Nat × List (Nat × ByteArray))) (t : HintTable) : HintTable :=
  es.foldl (fun t x => x.2.foldl (fun t y =>
    { t with priorities := t.priorities ++ [(x.1, priorityOf y.2)] }) t) t

theorem read_priority (t : HintTable) (base : Nat) (p : ByteArray)
    (es : List (Nat × List (Nat × ByteArray))) (hr : runPayload hintSection 0 base p = .ok es)
    (hd : ∀ x ∈ es, (x.2.map (·.1)).Nodup)
    (hp : ∀ x ∈ es, ∀ y ∈ x.2, y.1 = 0 ∧ ∃ pr,
      payloadValue priority "metadata.code.compilation_priority" y.2 = .ok (pr, false)) :
    t.read "metadata.code.compilation_priority" base p = .ok (foldPriorities es t) := by
  simp only [HintTable.read, hr]
  rw [except_ok_bind]
  rw [forIn_list_yield_ok _ (fun t x => x.2.foldl (fun t y =>
    { t with priorities := t.priorities ++ [(x.1, priorityOf y.2)] }) t) es ?_ t]
  · rfl
  intro x hx b
  simp only [eraseDups_eq_of_nodup (hd x hx), beq_self_eq_true, ↓reduceIte]
  rw [forIn_list_yield_ok _ (fun t y =>
    { t with priorities := t.priorities ++ [(x.1, priorityOf y.2)] }) x.2 ?_ b]
  · rfl
  intro y hy b
  obtain ⟨h0, pr, h1⟩ := hp x hx y hy
  have e : priorityOf y.2 = pr := by simp [priorityOf, h1]
  simp [h0, h1, e]
  rfl

/-! ## Payload values -/

theorem rest_skip {c : Cursor} {bs rest : List UInt8} (hp : c.pos ≤ c.bytes.size)
    (hc : c.rest = bs ++ rest) :
    ({ c with pos := c.pos + bs.length } : Cursor).rest = rest ∧
      c.pos + bs.length ≤ c.bytes.size := by
  refine ⟨?_, ?_⟩
  · simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.drop_left]
  · have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega

theorem run_reads_bind {α β : Type} {d : Dec α} {f : α → Dec β} {bs : List UInt8} {a : α}
    (h : Reads d bs a) {c : Cursor} {rest : List UInt8} (hp : c.pos ≤ c.bytes.size)
    (hc : c.rest = bs ++ rest) :
    (d >>= f).run c = (f a).run { c with pos := c.pos + bs.length } := by
  simp only [StateT.run_bind, h c rest hp hc]
  rfl

theorem run_peek_bind_nil {β : Type} {f : Option Nat → Dec β} {c : Cursor} (hc : c.rest = []) :
    (peekByte? >>= f).run c = (f none).run c := by
  have : ¬ c.pos < c.bytes.size := by
    simp only [Cursor.rest, List.drop_eq_nil_iff] at hc; simpa using hc
  simp [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, this]

theorem run_peek_bind_cons {β : Type} {f : Option Nat → Dec β} {c : Cursor} {b : UInt8}
    {r : List UInt8} (hc : c.rest = b :: r) :
    (peekByte? >>= f).run c = (f (some b.toNat)).run c := by
  obtain ⟨hp, hb⟩ := reads_cons_eq hc
  simp [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hp, hb]

/-- The writer's `call_targets` bytes of a list. -/
abbrev targetBytes (l : List (Nat × Nat)) : List UInt8 :=
  l.flatMap fun (f, p) => uleb f ++ uleb p

theorem targetBytes_length (l : List (Nat × Nat)) : l.length ≤ (targetBytes l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := List.length_pos_iff.2 (uleb_ne_nil x.1)
    simp only [targetBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem run_targets_go : ∀ (l : List (Nat × Nat)) (k : Nat) (acc : List (Nat × Nat)) (c : Cursor),
    (∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) → l.length < k → c.pos ≤ c.bytes.size →
    c.rest = targetBytes l →
    (callTargets.go k acc).run c = .ok (acc.reverse ++ l, { c with pos := c.pos + (targetBytes l).length })
  | [], k + 1, acc, c, _, _, _, hc => by
    rw [callTargets.go, run_peek_bind_nil (by simpa using hc)]
    simp [StateT.run, pure, StateT.pure, Except.pure]
  | (f, q) :: l, k + 1, acc, c, hb, hk, hp, hc => by
    have hf : f < 2 ^ 32 ∧ q < 2 ^ 32 := hb (f, q) List.mem_cons_self
    have hl : ∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32 := fun p hp => hb p (List.mem_cons_of_mem _ hp)
    obtain ⟨b, r, hu⟩ := List.exists_cons_of_ne_nil (uleb_ne_nil f)
    have hc' : c.rest = uleb f ++ (uleb q ++ targetBytes l) := by simpa using hc
    rw [callTargets.go, run_peek_bind_cons (b := b) (r := r ++ (uleb q ++ targetBytes l))
      (by rw [hc', hu]; rfl)]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [run_reads_bind (reads_u32 _ hf.1) hp hc']
    obtain ⟨hc₁, hp₁⟩ := rest_skip hp hc'
    have := run_reads_bind (f := fun x => callTargets.go k ((f, x) :: acc))
      (reads_u32 "call percentage" hf.2) hp₁ hc₁
    obtain ⟨hc₂, hp₂⟩ := rest_skip hp₁ hc₁
    rw [this, run_targets_go l k _ _ hl (by simp at hk; omega) hp₂ hc₂]
    simp [Nat.add_assoc]

theorem rest_bytes (bs : List UInt8) : ({ bytes := ⟨bs.toArray⟩ } : Cursor).rest = bs := by
  simp [Cursor.rest]

theorem payloadValue_targets (l : List (Nat × Nat)) (hb : ∀ p ∈ l, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32)
    (sec : String) : payloadValue callTargets sec ⟨(targetBytes l).toArray⟩ = .ok (l, false) := by
  have := run_targets_go l ((targetBytes l).length + 1) [] { bytes := ⟨(targetBytes l).toArray⟩ } hb
    (by have := targetBytes_length l; omega) (by simp) (rest_bytes _)
  have e : callTargets.run { bytes := ⟨(targetBytes l).toArray⟩ } =
      (callTargets.go ((targetBytes l).length + 1) []).run { bytes := ⟨(targetBytes l).toArray⟩ } := rfl
  simp only [payloadValue, e, this]
  simp [ByteArray.size]

theorem payloadValue_priority (pr : Priority) (hc : pr.compilation < 2 ^ 32)
    (ho : ∀ q, pr.optimization = some q → q < 2 ^ 32) (sec : String) :
    payloadValue priority sec ⟨(Binary.priorityPayload pr).toArray⟩ = .ok (pr, false) := by
  obtain ⟨c, o⟩ := pr
  simp only [Binary.priorityPayload] at hc ho ⊢
  have hc0 := rest_bytes (uleb c ++ (o.map uleb).getD [])
  simp only [payloadValue, priority]
  rw [run_reads_bind (reads_u32 _ hc) (by simp) hc0]
  obtain ⟨hc1, -⟩ := rest_skip (by simp) hc0
  cases o with
  | none =>
    rw [run_peek_bind_nil (by simpa using hc1)]
    simp [StateT.run, pure, StateT.pure, Except.pure, ByteArray.size]
  | some q =>
    have hq := ho q rfl
    obtain ⟨b, r, hu⟩ := List.exists_cons_of_ne_nil (uleb_ne_nil q)
    simp only [Option.map_some, Option.getD_some] at hc1 ⊢
    rw [run_peek_bind_cons (b := b) (r := r) (by rw [hc1, hu])]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hp1 : 0 + (uleb c).length ≤ (⟨(uleb c ++ uleb q).toArray⟩ : ByteArray).size := by
      simp [ByteArray.size]
    rw [run_reads_bind (rest := []) (reads_u32 _ hq) hp1 (by simpa using hc1)]
    simp [StateT.run, pure, StateT.pure, Except.pure, ByteArray.size]

/-! ## The writer's sections -/

theorem runPayload_hintSection (E : Binary.HintEntries) (hf : Fits.hintEntries E) {o : Out}
    (ho : (hintSectionContent E).run {} = .ok ((), o)) (base : Nat) :
    runPayload hintSection 0 base ⟨o.bytes⟩ = .ok (Norm.hintEntries E) := by
  obtain ⟨bs, he, hr⟩ := rb_hintSection E hf
  have e := he {}
  rw [ho] at e
  have eo : o.bytes = bs.toArray := by
    cases e; simp
  rw [eo]
  exact reads_runPayload hr 0 base

theorem mem_hintPayloads {hs : List (Nat × Hints Nat)} {g : Hints Nat → Option (List UInt8)}
    {y : Nat × List UInt8} (h : y ∈ Binary.hintPayloads hs g) :
    ∃ hh, (y.1, hh) ∈ hs ∧ g hh = some y.2 := by
  simp only [Binary.hintPayloads, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨o, hh⟩, hm, p, hp, rfl⟩ := h
  exact ⟨hh, hm, hp⟩

theorem hintPayloads_keys (hs : List (Nat × Hints Nat)) (g : Hints Nat → Option (List UInt8)) :
    ((Binary.hintPayloads hs g).map (·.1)).Sublist (hs.map (·.1)) := by
  induction hs with
  | nil => simp [Binary.hintPayloads]
  | cons x hs ih =>
    simp only [Binary.hintPayloads, List.filterMap_cons, List.map_cons] at ih ⊢
    cases g x.2 with
    | none => exact ih.cons _
    | some p => exact ih.cons_cons _

theorem hintPayloads_length (hs : List (Nat × Hints Nat)) (g : Hints Nat → Option (List UInt8)) :
    (Binary.hintPayloads hs g).length ≤ hs.length := by
  simpa using (hintPayloads_keys hs g).length_le

theorem mem_codeHintEntries {L : CodeHints} {g : Hints Nat → Option (List UInt8)}
    {e : Nat × List (Nat × List UInt8)} (h : e ∈ codeHintEntries L g) :
    ∃ x ∈ L, e = (x.1, Binary.hintPayloads x.2.1 g) := by
  simp only [codeHintEntries, List.mem_filterMap] at h
  obtain ⟨⟨fi, hs, pr⟩, hx, he⟩ := h
  refine ⟨_, hx, ?_⟩
  simp only at he
  split at he
  · cases he
  · cases he; rfl

theorem hintsSorted_nodup {hs : List (Nat × Hints Nat)} (h : HintsSorted hs) : (hs.map (·.1)).Nodup :=
  (List.pairwise_map.2 h).imp Nat.ne_of_lt

theorem fits_codeHintEntries (L : CodeHints) (hL : Fits.codeHints L)
    (g : Hints Nat → Option (List UInt8))
    (hg : ∀ x ∈ L, ∀ y ∈ x.2.1, ∀ p, g y.2 = some p → p.length < 2 ^ 32) :
    Fits.hintEntries (codeHintEntries L g) := by
  obtain ⟨-, hlen, hx⟩ := hL
  refine ⟨Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hlen, fun e he => ?_⟩
  obtain ⟨x, hxL, rfl⟩ := mem_codeHintEntries he
  obtain ⟨h1, -, h3, h4, -⟩ := hx x hxL
  refine ⟨h1, Nat.lt_of_le_of_lt (hintPayloads_length _ _) h3, fun y hy => ?_⟩
  obtain ⟨hh, hm, hp⟩ := mem_hintPayloads hy
  exact ⟨(h4 _ hm).1, hg x hxL _ hm _ hp⟩

/-- An entry the decoder reads from the writer's section: the function and offset of a hint
`hh` of `L`, with the payload `g hh`. -/
theorem mem_norm_codeHintEntries {L : CodeHints} {g : Hints Nat → Option (List UInt8)}
    {e : Nat × List (Nat × ByteArray)} (he : e ∈ Norm.hintEntries (codeHintEntries L g)) :
    ∃ x ∈ L, e.1 = x.1 ∧ (e.2.map (·.1)).Sublist (x.2.1.map (·.1)) ∧
      ∀ y ∈ e.2, ∃ hh p, (y.1, hh) ∈ x.2.1 ∧ g hh = some p ∧ y.2 = ⟨p.toArray⟩ := by
  simp only [Norm.hintEntries, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨x, hxL, rfl⟩ := mem_codeHintEntries he'
  refine ⟨x, hxL, rfl, by simpa [List.map_map, Function.comp_def] using hintPayloads_keys x.2.1 g, fun y hy => ?_⟩
  simp only [List.mem_map] at hy
  obtain ⟨⟨o, p⟩, hm, rfl⟩ := hy
  obtain ⟨hh, hm', hp⟩ := mem_hintPayloads hm
  exact ⟨hh, p, hm', hp, rfl⟩

theorem nodup_norm_codeHintEntries {L : CodeHints} (hL : Fits.codeHints L)
    (g : Hints Nat → Option (List UInt8)) :
    ∀ e ∈ Norm.hintEntries (codeHintEntries L g), (e.2.map (·.1)).Nodup := by
  intro e he
  obtain ⟨x, hxL, -, hs, -⟩ := mem_norm_codeHintEntries he
  exact hs.nodup (hintsSorted_nodup (hL.2.2 x hxL).2.1)

theorem foldHints_codeHintEntries (U : ByteArray → Hints Nat → Hints Nat)
    (C : Hints Nat → Hints Nat → Hints Nat) (g : Hints Nat → Option (List UInt8)) :
    ∀ (L : CodeHints) (t : HintTable),
      (∀ x ∈ L, ∀ y ∈ x.2.1, ∀ p, g y.2 = some p → U ⟨p.toArray⟩ = C y.2) →
      foldHints U (Norm.hintEntries (codeHintEntries L g)) t =
        L.foldl (fun t x => (x.2.1.filter fun y => (g y.2).isSome).foldl
          (fun t y => t.add x.1 y.1 (C y.2)) t) t := by
  have inner : ∀ (f : Nat) (hs : List (Nat × Hints Nat)) (t : HintTable),
      (∀ y ∈ hs, ∀ p, g y.2 = some p → U ⟨p.toArray⟩ = C y.2) →
      ((Binary.hintPayloads hs g).map fun y => (y.1, (⟨y.2.toArray⟩ : ByteArray))).foldl
          (fun t y => t.add f y.1 (U y.2)) t =
        (hs.filter fun y => (g y.2).isSome).foldl (fun t y => t.add f y.1 (C y.2)) t := by
    intro f hs
    induction hs with
    | nil => intro t _; rfl
    | cons y hs ih =>
      intro t hU
      have hU' : ∀ y ∈ hs, ∀ p, g y.2 = some p → U ⟨p.toArray⟩ = C y.2 :=
        fun z hz => hU z (List.mem_cons_of_mem _ hz)
      simp only [Binary.hintPayloads, List.filterMap_cons, List.filter_cons] at ih ⊢
      cases hg : g y.2 with
      | none => simpa using ih t hU'
      | some p =>
        simp only [Option.map_some, List.map_cons, List.foldl_cons, Option.isSome_some,
          ↓reduceIte]
        rw [hU y List.mem_cons_self p hg]
        exact ih _ hU'
  intro L
  induction L with
  | nil => intro t _; rfl
  | cons x L ih =>
    intro t hU
    have hU' : ∀ x ∈ L, ∀ y ∈ x.2.1, ∀ p, g y.2 = some p → U ⟨p.toArray⟩ = C y.2 :=
      fun z hz => hU z (List.mem_cons_of_mem _ hz)
    obtain ⟨fi, hs, pr⟩ := x
    have hi := inner fi hs t (hU _ List.mem_cons_self)
    simp only [codeHintEntries, List.filterMap_cons, List.foldl_cons] at ih ⊢
    cases hp : Binary.hintPayloads hs g with
    | nil =>
      rw [hp] at hi
      simp only [List.map_nil, List.foldl_nil] at hi
      rw [← hi]; exact ih t hU'
    | cons a l =>
      rw [hp] at hi
      simp only [List.map_cons, List.foldl_cons] at hi
      simp only [Norm.hintEntries, List.map_cons, foldHints, List.foldl_cons] at ih ⊢
      rw [hi]; exact ih _ hU'

theorem byteArray_single_get (b : UInt8) : (⟨#[b]⟩ : ByteArray)[0]! = b := rfl

theorem byteArray_single_size (b : UInt8) : (⟨#[b]⟩ : ByteArray).size = 1 := rfl

theorem copyHint_branch (h g : Hints Nat) :
    copyHint "metadata.code.branch_hint" h g = { g with branch := h.branch } := rfl

theorem copyHint_freq (h g : Hints Nat) :
    copyHint "metadata.code.instr_freq" h g = { g with freq := h.freq } := rfl

theorem copyHint_targets (h g : Hints Nat) :
    copyHint "metadata.code.call_targets" h g = { g with targets := h.targets } := rfl

theorem fits_of_codeHints {L : CodeHints} (hL : Fits.codeHints L) {x : Nat × List (Nat × Hints Nat) × Option Priority}
    (hx : x ∈ L) {y : Nat × Hints Nat} (hy : y ∈ x.2.1) : Fits.hints y.2 :=
  ((hL.2.2 x hx).2.2.2.1 y hy).2

theorem read_codeHint_branch (L : CodeHints) (hL : Fits.codeHints L) (t : HintTable) (base : Nat)
    {o : Out} (ho : (hintSectionContent (codeHintSection L "metadata.code.branch_hint")).run {} =
      .ok ((), o)) :
    t.read "metadata.code.branch_hint" base ⟨o.bytes⟩ =
      .ok (codeHintStep L "metadata.code.branch_hint" t) := by
  have hf := fits_codeHintEntries L hL Binary.branchPayload fun x _ y _ p hp => by
    simp only [Binary.branchPayload, Option.map_eq_some_iff] at hp
    obtain ⟨b, -, rfl⟩ := hp; simp
  rw [read_branch t base _ _ (runPayload_hintSection _ hf ho base)
    (nodup_norm_codeHintEntries hL _) ?_]
  · rw [foldHints_codeHintEntries _ (copyHint "metadata.code.branch_hint") _ L t ?_]
    · rfl
    intro x _ y _ p hp
    simp only [Binary.branchPayload, Option.map_eq_some_iff] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    funext g; rw [copyHint_branch]; cases b <;> simp [hb, byteArray_single_get]
  · intro e he ⟨o', pb⟩ hy
    obtain ⟨x, _, -, -, hy'⟩ := mem_norm_codeHintEntries he
    obtain ⟨hh, p, -, hp, rfl⟩ := hy' _ hy
    simp only [Binary.branchPayload, Option.map_eq_some_iff] at hp
    obtain ⟨b, -, rfl⟩ := hp
    cases b <;> exact ⟨byteArray_single_size _, by rw [byteArray_single_get]; decide⟩

theorem read_codeHint_freq (L : CodeHints) (hL : Fits.codeHints L) (t : HintTable) (base : Nat)
    {o : Out} (ho : (hintSectionContent (codeHintSection L "metadata.code.instr_freq")).run {} =
      .ok ((), o)) :
    t.read "metadata.code.instr_freq" base ⟨o.bytes⟩ =
      .ok (codeHintStep L "metadata.code.instr_freq" t) := by
  have hf := fits_codeHintEntries L hL Binary.freqPayload fun x _ y _ p hp => by
    simp only [Binary.freqPayload, Option.map_eq_some_iff] at hp
    obtain ⟨b, -, rfl⟩ := hp; simp
  rw [read_freq t base _ _ (runPayload_hintSection _ hf ho base)
    (nodup_norm_codeHintEntries hL _) ?_]
  · rw [foldHints_codeHintEntries _ (copyHint "metadata.code.instr_freq") _ L t ?_]
    · rfl
    intro x hx y hy p hp
    simp only [Binary.freqPayload, Option.map_eq_some_iff] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    have h256 := (fits_of_codeHints hL hx hy).1 v hv
    funext g; rw [copyHint_freq]; simp [hv, byteArray_single_get, Nat.mod_eq_of_lt h256]
  · intro e he ⟨o', pb⟩ hy
    obtain ⟨x, _, -, -, hy'⟩ := mem_norm_codeHintEntries he
    obtain ⟨hh, p, -, hp, rfl⟩ := hy' _ hy
    simp only [Binary.freqPayload, Option.map_eq_some_iff] at hp
    obtain ⟨v, -, rfl⟩ := hp
    simp [ByteArray.size]

theorem read_codeHint_targets (L : CodeHints) (hL : Fits.codeHints L) (t : HintTable) (base : Nat)
    {o : Out} (ho : (hintSectionContent (codeHintSection L "metadata.code.call_targets")).run {} =
      .ok ((), o)) :
    t.read "metadata.code.call_targets" base ⟨o.bytes⟩ =
      .ok (codeHintStep L "metadata.code.call_targets" t) := by
  have hf := fits_codeHintEntries L hL Binary.targetsPayload fun x hx y hy p hp => by
    simp only [Binary.targetsPayload, Option.map_eq_some_iff] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact ((fits_of_codeHints hL hx hy).2 l hl).2
  rw [read_targets t base _ _ (runPayload_hintSection _ hf ho base)
    (nodup_norm_codeHintEntries hL _) ?_]
  · rw [foldHints_codeHintEntries _ (copyHint "metadata.code.call_targets") _ L t ?_]
    · rfl
    intro x hx y hy p hp
    simp only [Binary.targetsPayload, Option.map_eq_some_iff] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    have e : targetsOf ⟨(targetBytes l).toArray⟩ = l := by
      simp [targetsOf, payloadValue_targets l ((fits_of_codeHints hL hx hy).2 l hl).1]
    funext g; rw [copyHint_targets, hl, e]
  · intro e he ⟨o', pb⟩ hy
    obtain ⟨x, hx, -, -, hy'⟩ := mem_norm_codeHintEntries he
    obtain ⟨hh, p, hm, hp, rfl⟩ := hy' _ hy
    simp only [Binary.targetsPayload, Option.map_eq_some_iff] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact ⟨l, false, payloadValue_targets l ((fits_of_codeHints hL hx hm).2 l hl).1 _⟩

theorem mem_codePriorityEntries {L : CodeHints} {e : Nat × List (Nat × List UInt8)}
    (h : e ∈ codePriorityEntries L) :
    ∃ x ∈ L, ∃ pr, x.2.2 = some pr ∧ e = (x.1, [(0, Binary.priorityPayload pr)]) := by
  simp only [codePriorityEntries, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨fi, hs, pr⟩, hx, p, hp, rfl⟩ := h
  exact ⟨_, hx, p, hp, rfl⟩

theorem priorityPayload_length (pr : Priority) (hc : pr.compilation < 2 ^ 32)
    (ho : ∀ q, pr.optimization = some q → q < 2 ^ 32) :
    (Binary.priorityPayload pr).length < 2 ^ 32 := by
  obtain ⟨c, o⟩ := pr
  have h1 := uleb_length_le 5 c (by omega) (by simp at hc ⊢; omega)
  cases o with
  | none => simp [Binary.priorityPayload]; omega
  | some q =>
    have h2 := uleb_length_le 5 q (by omega) (by have := ho q rfl; simp at this ⊢; omega)
    simp [Binary.priorityPayload]; omega

theorem foldPriorities_codePriorityEntries (L : CodeHints) (hL : Fits.codeHints L) (t : HintTable) :
    foldPriorities (Norm.hintEntries (codePriorityEntries L)) t =
      { t with priorities := t.priorities ++ L.filterMap fun x => x.2.2.map (x.1, ·) } := by
  obtain ⟨-, -, hx⟩ := hL
  induction L generalizing t with
  | nil => simp [codePriorityEntries, Norm.hintEntries, foldPriorities]
  | cons x L ih =>
    have hx' : ∀ y ∈ L, _ := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨fi, hs, pr⟩ := x
    cases pr with
    | none =>
      simpa [codePriorityEntries, Norm.hintEntries, foldPriorities] using ih t hx'
    | some pr =>
      obtain ⟨-, -, -, -, hpr⟩ := hx _ List.mem_cons_self
      obtain ⟨hc, ho⟩ := hpr pr rfl
      have e : priorityOf ⟨(Binary.priorityPayload pr).toArray⟩ = pr := by
        simp [priorityOf, payloadValue_priority pr hc ho]
      have := ih { t with priorities := t.priorities ++ [(fi, pr)] } hx'
      simp only [codePriorityEntries, Norm.hintEntries, foldPriorities] at this ⊢
      simp [e, this]

theorem read_codeHint_priority (L : CodeHints) (hL : Fits.codeHints L) (t : HintTable)
    (base : Nat) {o : Out}
    (ho : (hintSectionContent (codeHintSection L "metadata.code.compilation_priority")).run {} =
      .ok ((), o)) :
    t.read "metadata.code.compilation_priority" base ⟨o.bytes⟩ =
      .ok (codeHintStep L "metadata.code.compilation_priority" t) := by
  have hf : Fits.hintEntries (codePriorityEntries L) := by
    refine ⟨Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hL.2.1, fun e he => ?_⟩
    obtain ⟨x, hx, pr, hpr, rfl⟩ := mem_codePriorityEntries he
    obtain ⟨h1, -, -, -, h5⟩ := hL.2.2 x hx
    obtain ⟨hc, ho⟩ := h5 pr hpr
    refine ⟨h1, by simp, fun y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    exact ⟨by simp, priorityPayload_length pr hc ho⟩
  rw [read_priority t base _ _ (runPayload_hintSection _ hf ho base) ?_ ?_]
  · rw [foldPriorities_codePriorityEntries L hL t]; rfl
  · intro e he
    simp only [Norm.hintEntries, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨x, hx, pr, hpr, rfl⟩ := mem_codePriorityEntries he'
    simp
  · intro e he y hy
    simp only [Norm.hintEntries, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨x, hx, pr, hpr, rfl⟩ := mem_codePriorityEntries he'
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    obtain ⟨hc, ho⟩ := (hL.2.2 x hx).2.2.2.2 pr hpr
    exact ⟨rfl, pr, payloadValue_priority pr hc ho _⟩

/-- **One writer section.** Reading the writer's section `n` for `L` is `codeHintStep L n`. -/
theorem read_codeHintSection (L : CodeHints) (hL : Fits.codeHints L) {n : String}
    (hn : n ∈ hintSectionNames) (t : HintTable) (base : Nat) {o : Out}
    (ho : (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o)) :
    t.read n base ⟨o.bytes⟩ = .ok (codeHintStep L n t) := by
  simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact read_codeHint_branch L hL t base ho
  · exact read_codeHint_freq L hL t base ho
  · exact read_codeHint_targets L hL t base ho
  · exact read_codeHint_priority L hL t base ho

/-! ## The composed table -/

theorem foldl_hintTable_inv {β : Type} (P : HintTable → Prop) (step : HintTable → β → HintTable) :
    ∀ (l : List β), (∀ t, ∀ y ∈ l, P t → P (step t y)) → ∀ t, P t → P (l.foldl step t) := by
  intro l
  induction l with
  | nil => intro _ t ht; exact ht
  | cons y l ih =>
    intro h t ht
    exact ih (fun t z hz => h t z (List.mem_cons_of_mem _ hz)) _ (h t y List.mem_cons_self ht)

/-- A property every `add` at a function of `L` keeps is kept by a hint section's step. -/
theorem codeHintStep_inv (P : HintTable → Prop) (L : CodeHints)
    (hP : ∀ t, ∀ x ∈ L, ∀ o g, P t → P (t.add x.1 o g)) {n : String}
    (hn : n ≠ "metadata.code.compilation_priority") (t : HintTable) (ht : P t) :
    P (codeHintStep L n t) := by
  simp only [codeHintStep, hn, ↓reduceIte]
  refine foldl_hintTable_inv P _ L (fun t x hx htx => ?_) t ht
  exact foldl_hintTable_inv P _ _ (fun t y _ hty => hP t x hx _ _ hty) t htx

/-- The lookup of a hint list at an offset. -/
def hintLk (hs : List (Nat × Hints Nat)) (off : Nat) : Option (Hints Nat) :=
  (hs.find? (·.1 == off)).map (·.2)

/-- Merge the hint `o` (if any) into `x` with `C`. -/
def hintUpd (o : Option (Hints Nat)) (x : Option (Hints Nat)) (C : Hints Nat → Hints Nat → Hints Nat) :
    Option (Hints Nat) :=
  match o with
  | some h => some (C h (x.getD {}))
  | none => x

theorem hintLk_cons_ne {y : Nat × Hints Nat} {hs : List (Nat × Hints Nat)} {off : Nat}
    (h : y.1 ≠ off) : hintLk (y :: hs) off = hintLk hs off := by
  have : (y.1 == off) = false := by simpa using h
  simp [hintLk, this]

theorem hintLk_cons_eq {y : Nat × Hints Nat} {hs : List (Nat × Hints Nat)} :
    hintLk (y :: hs) y.1 = some y.2 := by
  simp [hintLk]

theorem hintLk_none {hs : List (Nat × Hints Nat)} {off : Nat} (h : off ∉ hs.map (·.1)) :
    hintLk hs off = none := by
  simp only [hintLk, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro y hy e; exact h (e ▸ List.mem_map_of_mem hy)

theorem look_foldl_add (f : Nat) (C : Hints Nat → Hints Nat → Hints Nat) :
    ∀ (l : List (Nat × Hints Nat)) (t : HintTable), (l.map (·.1)).Nodup → ∀ f' off,
      (l.foldl (fun t y => t.add f y.1 (C y.2)) t).look f' off =
        if f' = f then hintUpd (hintLk l off) (t.look f off) C else t.look f' off := by
  intro l
  induction l with
  | nil => intro t _ f' off; by_cases h : f' = f <;> simp [h, hintUpd, hintLk]
  | cons y l ih =>
    intro t hd f' off
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [List.foldl_cons]
    rw [ih _ hd.2, look_add, look_add]
    by_cases h : f' = f
    · subst h
      by_cases ho : off = y.1
      · subst ho
        simp [hintLk_none hd.1, hintLk_cons_eq, hintUpd]
      · simp [ho, hintLk_cons_ne (Ne.symm ho)]
    · simp [h]

theorem hintLk_filter (hs : List (Nat × Hints Nat)) (hd : (hs.map (·.1)).Nodup)
    (p : Hints Nat → Bool) (off : Nat) :
    hintLk (hs.filter fun y => p y.2) off = (hintLk hs off).filter p := by
  induction hs with
  | nil => simp [hintLk]
  | cons y hs ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    by_cases ho : y.1 = off
    · subst ho
      have hn : hintLk (hs.filter fun y => p y.2) y.1 = none :=
        hintLk_none fun hm => hd.1 ((List.filter_sublist.map _).subset hm)
      rw [hintLk_cons_eq]
      by_cases hp : p y.2 = true
      · rw [List.filter_cons_of_pos (p := fun z : Nat × Hints Nat => p z.2) hp, hintLk_cons_eq]; simp [Option.filter, hp]
      · rw [List.filter_cons_of_neg (p := fun z : Nat × Hints Nat => p z.2) hp, hn]; simp [Option.filter, hp]
    · rw [hintLk_cons_ne ho, ← ih hd.2]
      by_cases hp : p y.2 = true
      · rw [List.filter_cons_of_pos (p := fun z : Nat × Hints Nat => p z.2) hp, hintLk_cons_ne ho]
      · rw [List.filter_cons_of_neg (p := fun z : Nat × Hints Nat => p z.2) hp]

theorem CodeHints.hintsOf_cons_self (x : Nat × List (Nat × Hints Nat) × Option Priority)
    (L : CodeHints) : CodeHints.hintsOf (x :: L) x.1 = x.2.1 := by
  simp [CodeHints.hintsOf]

theorem CodeHints.hintsOf_cons_ne {x : Nat × List (Nat × Hints Nat) × Option Priority}
    {L : CodeHints} {f : Nat} (h : x.1 ≠ f) : CodeHints.hintsOf (x :: L) f = CodeHints.hintsOf L f := by
  have : (x.1 == f) = false := by simpa using h
  simp [CodeHints.hintsOf, this]

theorem CodeHints.hintsOf_none {L : CodeHints} {f : Nat} (h : f ∉ L.map (·.1)) :
    CodeHints.hintsOf L f = [] := by
  have : L.find? (·.1 == f) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]
    intro y hy e; exact h (e ▸ List.mem_map_of_mem hy)
  simp [CodeHints.hintsOf, this]

/-- What a hint section's step does at one (function, offset). -/
theorem look_codeHintStep (L : CodeHints) (hk : (L.map (·.1)).Nodup)
    (ho : ∀ x ∈ L, (x.2.1.map (·.1)).Nodup) {n : String}
    (hn : n ≠ "metadata.code.compilation_priority") (t : HintTable) (f off : Nat) :
    (codeHintStep L n t).look f off =
      hintUpd ((hintLk (L.hintsOf f) off).filter fun h => (hintPayloadOf n h).isSome) (t.look f off)
        (copyHint n) := by
  simp only [codeHintStep, hn, ↓reduceIte]
  induction L generalizing t with
  | nil => simp [CodeHints.hintsOf, hintLk, hintUpd]
  | cons x L ih =>
    simp only [List.map_cons, List.nodup_cons] at hk
    have hx := ho x List.mem_cons_self
    have ho' : ∀ y ∈ L, (y.2.1.map (·.1)).Nodup := fun y hy => ho y (List.mem_cons_of_mem _ hy)
    simp only [List.foldl_cons]
    rw [ih hk.2 ho']
    have hfd : ((x.2.1.filter fun y => (hintPayloadOf n y.2).isSome).map (·.1)).Nodup :=
      (List.filter_sublist.map _).nodup hx
    rw [look_foldl_add _ _ _ _ hfd]
    by_cases h : f = x.1
    · subst h
      rw [CodeHints.hintsOf_none hk.1, CodeHints.hintsOf_cons_self,
        hintLk_filter _ hx (fun h => (hintPayloadOf n h).isSome)]
      simp [hintLk, hintUpd]
    · rw [CodeHints.hintsOf_cons_ne (Ne.symm h)]
      simp [h]

theorem hintPayloadOf_branch :
    hintPayloadOf "metadata.code.branch_hint" = Binary.branchPayload := rfl
theorem hintPayloadOf_freq : hintPayloadOf "metadata.code.instr_freq" = Binary.freqPayload := rfl
theorem hintPayloadOf_targets :
    hintPayloadOf "metadata.code.call_targets" = Binary.targetsPayload := rfl

theorem filter_of_hintPayloads_nil {hs : List (Nat × Hints Nat)} {g : Hints Nat → Option (List UInt8)}
    (h : Binary.hintPayloads hs g = []) : hs.filter (fun y => (g y.2).isSome) = [] := by
  simp only [Binary.hintPayloads, List.filterMap_eq_nil_iff, Option.map_eq_none_iff] at h
  simp only [List.filter_eq_nil_iff, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not]
  intro y hy; exact h y hy

theorem codeHintStep_of_nil (L : CodeHints) {n : String} {g : Hints Nat → Option (List UInt8)}
    (hg : hintPayloadOf n = g) (hn : n ≠ "metadata.code.compilation_priority")
    (h : codeHintEntries L g = []) (t : HintTable) : codeHintStep L n t = t := by
  subst hg
  simp only [codeHintStep, hn, ↓reduceIte]
  simp only [codeHintEntries, List.filterMap_eq_nil_iff] at h
  induction L generalizing t with
  | nil => rfl
  | cons x L ih =>
    have hx := h x List.mem_cons_self
    have hp : Binary.hintPayloads x.2.1 (hintPayloadOf n) = [] := by
      revert hx; cases Binary.hintPayloads x.2.1 (hintPayloadOf n) <;> simp
    simp only [List.foldl_cons, filter_of_hintPayloads_nil hp, List.foldl_nil]
    exact ih t (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- An absent section is the writer's empty one: its step does nothing. -/
theorem codeHintStep_nil (L : CodeHints) {n : String} (hn : n ∈ hintSectionNames)
    (h : codeHintSection L n = []) (t : HintTable) : codeHintStep L n t = t := by
  simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact codeHintStep_of_nil L hintPayloadOf_branch (by decide) h t
  · exact codeHintStep_of_nil L hintPayloadOf_freq (by decide) h t
  · exact codeHintStep_of_nil L hintPayloadOf_targets (by decide) h t
  · simp only [codePriorityEntries, codeHintSection, List.filterMap_eq_nil_iff,
      Option.map_eq_none_iff] at h
    have : (L.filterMap fun x => x.2.2.map (x.1, ·)) = [] := by
      simp only [List.filterMap_eq_nil_iff, Option.map_eq_none_iff]; exact h
    simp [codeHintStep, this]

theorem readHintStep_writer (L : CodeHints) (hL : Fits.codeHints L)
    (hs : List (String × Nat × ByteArray))
    (hpres : ∀ n ∈ hintSectionNames, ∀ x, hs.find? (·.1 == n) = some x →
      ∃ o : Out, (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o) ∧
        x.2.2 = ⟨o.bytes⟩)
    (habs : ∀ n ∈ hintSectionNames, hs.find? (·.1 == n) = none → codeHintSection L n = [])
    {n : String} (hn : n ∈ hintSectionNames) (t : HintTable) :
    readHintStep hs t n = .ok (codeHintStep L n t) := by
  unfold readHintStep
  cases hf : hs.find? (·.1 == n) with
  | some x =>
    obtain ⟨o, ho, hx⟩ := hpres n hn x hf
    obtain ⟨_, base, p⟩ := x
    simp only at hx ⊢
    subst hx
    exact read_codeHintSection L hL hn t base ho
  | none =>
    rw [codeHintStep_nil L hn (habs n hn hf)]; rfl

/-- The table the writer's four sections give. -/
def writerTable (L : CodeHints) : HintTable :=
  codeHintStep L "metadata.code.compilation_priority" (codeHintStep L "metadata.code.call_targets"
    (codeHintStep L "metadata.code.instr_freq" (codeHintStep L "metadata.code.branch_hint" {})))

theorem readHintSections_writer (L : CodeHints) (hL : Fits.codeHints L)
    (hs : List (String × Nat × ByteArray))
    (hpres : ∀ n ∈ hintSectionNames, ∀ x, hs.find? (·.1 == n) = some x →
      ∃ o : Out, (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o) ∧
        x.2.2 = ⟨o.bytes⟩)
    (habs : ∀ n ∈ hintSectionNames, hs.find? (·.1 == n) = none → codeHintSection L n = []) :
    readHintSections hs = .ok (writerTable L) := by
  have step := fun n hn t => readHintStep_writer L hL hs hpres habs (n := n) hn t
  simp only [readHintSections, hintSectionNames, List.foldlM_cons, List.foldlM_nil]
  rw [step _ (by simp [hintSectionNames]), except_ok_bind, step _ (by simp [hintSectionNames]),
    except_ok_bind, step _ (by simp [hintSectionNames]), except_ok_bind,
    step _ (by simp [hintSectionNames]), except_ok_bind]
  rfl

/-- The three hint sections rebuild a hint field by field from `{}`: a nonempty hint comes
back, an empty one is absent. -/
theorem hintUpd_three (h0 : Option (Hints Nat)) :
    hintUpd (h0.filter fun h => (hintPayloadOf "metadata.code.call_targets" h).isSome)
      (hintUpd (h0.filter fun h => (hintPayloadOf "metadata.code.instr_freq" h).isSome)
        (hintUpd (h0.filter fun h => (hintPayloadOf "metadata.code.branch_hint" h).isSome) none
          (copyHint "metadata.code.branch_hint"))
        (copyHint "metadata.code.instr_freq"))
      (copyHint "metadata.code.call_targets") = h0.filter (· != {}) := by
  rw [hintPayloadOf_branch, hintPayloadOf_freq, hintPayloadOf_targets]
  cases h0 with
  | none => simp [hintUpd]
  | some h =>
    obtain ⟨b, fr, tg⟩ := h
    have e : ∀ x : Hints Nat, copyHint "metadata.code.branch_hint" ⟨b, fr, tg⟩ x =
      { x with branch := b } := fun _ => rfl
    have e' : ∀ x : Hints Nat, copyHint "metadata.code.instr_freq" ⟨b, fr, tg⟩ x =
      { x with freq := fr } := fun _ => rfl
    have e'' : ∀ x : Hints Nat, copyHint "metadata.code.call_targets" ⟨b, fr, tg⟩ x =
      { x with targets := tg } := fun _ => rfl
    cases b <;> cases fr <;> cases tg <;>
      simp [hintUpd, Option.filter, Binary.branchPayload, Binary.freqPayload, Binary.targetsPayload,
        e, e', e'']

/-- What `writerTable` keeps through the hint sections. -/
def WriterTableInv (L : CodeHints) (t : HintTable) : Prop :=
  t.outside = [] ∧ t.normalized = [] ∧ t.priorities = [] ∧
    (∀ f, ((t.hintsOf f).map (·.1)).Nodup) ∧ ∀ k ∈ t.hints.map (·.1), k ∈ L.map (·.1)

theorem writerTableInv_add (L : CodeHints) (t : HintTable) (x : Nat × List (Nat × Hints Nat) × Option Priority)
    (hx : x ∈ L) (o : Nat) (g : Hints Nat → Hints Nat) (ht : WriterTableInv L t) : WriterTableInv L (t.add x.1 o g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  refine ⟨h1, h2, h3, add_offsets_nodup t _ _ _ h4, fun k hk => ?_⟩
  rcases add_keys t _ _ _ k hk with h | rfl
  · exact h5 k h
  · exact List.mem_map_of_mem hx

theorem codeHints_offsets_nodup {L : CodeHints} (hL : Fits.codeHints L) (f : Nat) :
    ((L.hintsOf f).map (·.1)).Nodup := by
  unfold CodeHints.hintsOf
  cases h : L.find? (·.1 == f) with
  | none => simp
  | some x => exact hintsSorted_nodup (hL.2.2 x (List.mem_of_find?_eq_some h)).2.1

theorem find?_priorities (L : CodeHints) (hk : (L.map (·.1)).Nodup) (f : Nat) :
    ((L.filterMap fun x => x.2.2.map (x.1, ·)).find? (·.1 == f)).map (·.2) = L.priorityOf f := by
  induction L with
  | nil => simp [CodeHints.priorityOf]
  | cons x L ih =>
    simp only [List.map_cons, List.nodup_cons] at hk
    by_cases h : x.1 = f
    · subst h
      have hn : ((L.filterMap fun x => x.2.2.map (x.1, ·)).find? (·.1 == x.1)) = none := by
        simp only [List.find?_eq_none, List.mem_filterMap, Option.map_eq_some_iff, beq_iff_eq]
        rintro _ ⟨y, hy, p, -, rfl⟩ e
        exact hk.1 (e ▸ List.mem_map_of_mem hy)
      cases hp : x.2.2 with
      | none => simp [CodeHints.priorityOf, hp, hn]
      | some p => simp [CodeHints.priorityOf, hp]
    · have : (x.1 == f) = false := by simpa using h
      have ih' := ih hk.2
      simp only [CodeHints.priorityOf] at ih' ⊢
      cases hp : x.2.2 with
      | none =>
        simp only [List.filterMap_cons, hp, Option.map_none, List.find?_cons, this]
        exact ih'
      | some p =>
        simp only [List.filterMap_cons, hp, Option.map_some, List.find?_cons, this]
        exact ih'

/-- **The composed table.** -/
theorem writerTable_spec (L : CodeHints) (hL : Fits.codeHints L) :
    (writerTable L).outside = [] ∧ (writerTable L).normalized = [] ∧
    (∀ f, (((writerTable L).hintsOf f).map (·.1)).Nodup) ∧
    (∀ f off, hintsAt off ((writerTable L).hintsOf f) =
      hintsAt off ((L.hintsOf f).filter (·.2 != {}))) ∧
    (∀ f, ((writerTable L).priorities.find? (·.1 == f)).map (·.2) = L.priorityOf f) ∧
    (∀ f ∈ (writerTable L).hints.map (·.1), f ∈ L.map (·.1)) ∧
    (∀ f ∈ (writerTable L).priorities.map (·.1), f ∈ L.map (·.1)) := by
  have hk := hL.1
  have ho : ∀ x ∈ L, (x.2.1.map (·.1)).Nodup := fun x hx => hintsSorted_nodup (hL.2.2 x hx).2.1
  have inv := fun n (hn : n ≠ "metadata.code.compilation_priority") =>
    codeHintStep_inv (WriterTableInv L) L (fun t x hx o g ht => writerTableInv_add L t x hx o g ht) hn
  have h0 : WriterTableInv L {} := ⟨rfl, rfl, rfl, fun f => by simp [HintTable.hintsOf], by simp⟩
  have hT3 := inv "metadata.code.call_targets" (by decide) _
    (inv "metadata.code.instr_freq" (by decide) _ (inv "metadata.code.branch_hint" (by decide) _ h0))
  generalize hT : codeHintStep L "metadata.code.call_targets"
    (codeHintStep L "metadata.code.instr_freq" (codeHintStep L "metadata.code.branch_hint" {})) = T3
    at hT3
  have hlook : ∀ f off, T3.look f off = (hintLk (L.hintsOf f) off).filter (· != {}) := by
    intro f off
    rw [← hT, look_codeHintStep L hk ho (by decide), look_codeHintStep L hk ho (by decide),
      look_codeHintStep L hk ho (by decide)]
    have : ({} : HintTable).look f off = none := by simp [HintTable.look, HintTable.hintsOf]
    rw [this]
    exact hintUpd_three _
  have hW : writerTable L = { T3 with priorities := T3.priorities ++
      (L.filterMap fun x => x.2.2.map (x.1, ·)) } := by
    rw [writerTable, hT]; simp [codeHintStep]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT3
  rw [hW]
  refine ⟨h1, h2, h4, fun f off => ?_, fun f => ?_, h5, fun f hf => ?_⟩
  · have e : T3.hintsOf f = ({ T3 with priorities := T3.priorities ++
        (L.filterMap fun x => x.2.2.map (x.1, ·)) } : HintTable).hintsOf f := rfl
    rw [← e, hintsAt_of_nodup _ (h4 f),
      hintsAt_of_nodup _ ((List.filter_sublist.map _).nodup (codeHints_offsets_nodup hL f))]
    have := hlook f off
    simp only [HintTable.look] at this
    rw [this, ← hintLk_filter _ (codeHints_offsets_nodup hL f) (· != {})]
    rfl
  · simp only [h3, List.nil_append]
    exact find?_priorities L hk f
  · simp only [h3, List.nil_append, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at hf
    obtain ⟨_, ⟨x, hx, p, -, rfl⟩, rfl⟩ := hf
    exact List.mem_map_of_mem hx

/-- **The code-metadata loop on the writer's sections.** -/
theorem readHintSections_codeHints (L : CodeHints) (hL : Fits.codeHints L)
    (hs : List (String × Nat × ByteArray))
    (hpres : ∀ n ∈ hintSectionNames, ∀ x, hs.find? (·.1 == n) = some x →
      ∃ o : Out, (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o) ∧
        x.2.2 = ⟨o.bytes⟩)
    (habs : ∀ n ∈ hintSectionNames, hs.find? (·.1 == n) = none → codeHintSection L n = []) :
    ∃ t, readHintSections hs = .ok t ∧ t.outside = [] ∧ t.normalized = [] ∧
      (∀ f, ((t.hintsOf f).map (·.1)).Nodup) ∧
      (∀ f off, hintsAt off (t.hintsOf f) = hintsAt off ((L.hintsOf f).filter (·.2 != {}))) ∧
      (∀ f, (t.priorities.find? (·.1 == f)).map (·.2) = L.priorityOf f) ∧
      (∀ f ∈ t.hints.map (·.1), f ∈ L.map (·.1)) ∧
      (∀ f ∈ t.priorities.map (·.1), f ∈ L.map (·.1)) :=
  ⟨_, readHintSections_writer L hL hs hpres habs, writerTable_spec L hL⟩

/-! ## The writer's framing -/

theorem codeMetadataSection_eq (nm : String) (entries : Binary.HintEntries) :
    Binary.codeMetadataSection nm entries =
      (unless entries.isEmpty do
        Binary.customSection ("metadata.code." ++ nm) (hintSectionContent entries)) := rfl

theorem codeHintEntries_writer (indexed : List (Nat × CodeMetadata × Out))
    (g : Hints Nat → Option (List UInt8)) :
    codeHintEntries (writerCodeHints indexed) g =
      indexed.filterMap fun (fi, _, o) =>
        match Binary.hintPayloads o.hints.toList g with
        | [] => none
        | l => some (fi, l) := by
  simp only [codeHintEntries, writerCodeHints, List.filterMap_map]
  rfl

theorem codePriorityEntries_writer (indexed : List (Nat × CodeMetadata × Out)) :
    codePriorityEntries (writerCodeHints indexed) =
      indexed.filterMap fun (fi, c, _) =>
        c.priority.map fun p => (fi, [(0, Binary.priorityPayload p)]) := by
  simp only [codePriorityEntries, writerCodeHints, List.filterMap_map]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

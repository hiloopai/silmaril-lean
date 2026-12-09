module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

public section

/-! # Readback of section payloads: imports, declarations, locals -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Indices written with the signed writer, names -/

theorem emits_sIdx {n : Nat} (w : String) (h : n < 2 ^ 32) : Emits (Binary.sIdx n w) (sleb n) := by
  simp only [Binary.sIdx, h, ↓reduceIte]; exact emits_bytes _

theorem reads_u32_sleb (w : String) {n : Nat} (h : n < 2 ^ 32) : Reads (u32 w) (sleb n) n := by
  have := reads_readU_sleb 32 w (i := n) (by omega) (by simpa using h)
    (sleb_length_le 5 _ (by omega) (by omega) (by omega))
  have e : ((n : Int)).toNat = n := by simp
  rw [e] at this; exact this

theorem rb_sIdx (w w' : String) {n : Nat} (h : n < 2 ^ 32) :
    ∃ bs, Emits (Binary.sIdx n w) bs ∧ Reads (u32 w') bs n :=
  ⟨_, emits_sIdx w h, reads_u32_sleb w' h⟩

theorem byteArray_toList_loop (bs : ByteArray) :
    ∀ k i r, bs.size - i = k → ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r hk
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp [this, List.drop_eq_nil_of_le (show bs.data.toList.length ≤ i by simp; omega)]
  | succ k ih =>
    intro i r hk
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hl : i < bs.data.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hl]
    simp [ByteArray.get!, hi]

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, byteArray_toList_loop bs _ 0 [] rfl]

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
  simp [String.fromUTF8?, s.isValidUTF8]

theorem rb_name (s : String) (h : s.utf8ByteSize < 2 ^ 32) :
    ∃ bs, Emits (Binary.name s) bs ∧ Reads name bs s := by
  have hs : s.toUTF8.size < 2 ^ 32 := by simpa using h
  refine ⟨uleb s.toUTF8.size ++ s.toUTF8.data.toList, ?_, ?_⟩
  · have := emits_seq (emits_u32 "name length" hs) (emits_bytes s.toUTF8.data.toList)
    simpa [Binary.name, byteArray_toList] using this
  · unfold name
    refine reads_bind (reads_u32 _ hs) (reads_pos_bind fun _ => ?_)
    have := reads_readBytes "name" s.toUTF8.data.toList
    simp only [Array.length_toList, ByteArray.size_data] at this
    refine reads_bind_nil this ?_
    simp only [fromUTF8?_toUTF8]
    exact reads_pure _

/-! ## Declaration sections -/

theorem rb_functions (fs : List Nat) (hl : fs.length < 2 ^ 32) (h : ∀ f ∈ fs, f < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (Binary.sIdx · "type index") fs) bs ∧
      Reads (vec (u32 "type index") "function") bs fs := by
  have := rb_vec (Binary.sIdx · "type index") (u32 "type index") id fs "function" hl
    fun f hf => rb_sIdx _ _ (h f hf)
  simpa using this

theorem rb_memories (ms : List Limits) (hl : ms.length < 2 ^ 32)
    (h : ∀ m ∈ ms, Fits.limits true m) :
    ∃ bs, Emits (Binary.vec Binary.limits ms) bs ∧ Reads (vec (limits true) "memory") bs ms := by
  have := rb_vec Binary.limits (limits true) id ms "memory" hl fun m hm => rb_limits true m (h m hm)
  simpa using this

theorem rb_tags (ts : List Nat) (hl : ts.length < 2 ^ 32) (h : ∀ t ∈ ts, t < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun t => do Binary.byte 0x00; Binary.sIdx t "type index") ts) bs ∧
      Reads (vec tag "tag") bs ts := by
  have := rb_vec (fun t => do Binary.byte 0x00; Binary.sIdx t "type index") tag id ts "tag" hl
    fun t ht => ⟨_, emits_seq (emits_byte 0) (emits_sIdx _ (h t ht)), by
      unfold tag
      exact reads_pos_bind fun _ => reads_readByte_bind _ _ (by
        simp; exact reads_u32_sleb _ (h t ht))⟩
  simpa using this

theorem reads_externKind (k : ExternKind) :
    Reads externKind [(Binary.externKindByte k).toUInt8] k := by
  unfold externKind
  refine reads_pos_bind fun _ => reads_readByte_bind _ _ ?_
  cases k <;> simp [Binary.externKindByte] <;> exact reads_pure _

theorem rb_exports (es : List Export) (hl : es.length < 2 ^ 32)
    (h : ∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32 ∧ e.index < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun e => do
        Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
        Binary.sIdx e.index "export index") es) bs ∧
      Reads (vec «export» "export") bs es := by
  have := rb_vec (fun e => do
      Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
      Binary.sIdx e.index "export index") «export» id es "export" hl fun e he => by
    obtain ⟨hn, hi⟩ := h e he
    obtain ⟨bn, en, rn⟩ := rb_name e.name hn
    refine ⟨_, emits_seq en (emits_seq (emits_byte _) (emits_sIdx _ hi)), ?_⟩
    unfold «export»
    exact reads_bind rn (reads_bind (reads_externKind e.kind)
      (reads_bind_nil (reads_u32_sleb _ hi) (reads_pure _)))
  simpa using this

theorem rb_start (s : Nat) (h : s < 2 ^ 32) :
    ∃ bs, Emits (Binary.sIdx s "function index") bs ∧ Reads (u32 "function index") bs s :=
  rb_sIdx _ _ h

theorem rb_types (ts : List BRecType) (hl : ts.length < 2 ^ 32) (h : ∀ t ∈ ts, Fits.recType t) :
    ∃ bs, Emits (Binary.vec Binary.recType ts) bs ∧
      Reads (vec recType "recursion group") bs (ts.map Norm.recType) :=
  rb_vec Binary.recType recType Norm.recType ts _ hl fun t ht => rb_recType t (h t ht)

/-! ## Locals -/

theorem coalesce_expand (l : List BValType) :
    (Binary.coalesceLocals l).flatMap (fun p => List.replicate p.1 p.2) = l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [Binary.coalesceLocals]
    split
    · rename_i n t' rest h
      rw [h] at ih
      split
      · rename_i e
        have : t = t' := by simpa using e
        subst this
        simp only [List.flatMap_cons] at ih ⊢
        rw [← ih, List.replicate_succ]; rfl
      · simp only [List.flatMap_cons] at ih ⊢
        rw [← ih]; simp
    · rename_i h
      rw [h] at ih; simp at ih; simp [ih]

theorem coalesce_maximal (l : List BValType) : locals.maximal (Binary.coalesceLocals l) = true := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    simp only [Binary.coalesceLocals]
    split
    · rename_i n t' rest h
      rw [h] at ih
      split
      · rename_i e
        cases rest with
        | nil => simp [locals.maximal]
        | cons q rest =>
          have : t = t' := by simpa using e
          subst this
          simp only [locals.maximal, Bool.and_eq_true] at ih ⊢
          exact ⟨⟨by simp, ih.1.2⟩, ih.2⟩
      · rename_i e
        have hn : n ≠ 0 := by
          cases rest with
          | nil => simpa [locals.maximal] using ih
          | cons q rest => simp [locals.maximal] at ih; exact ih.1.1
        simp only [locals.maximal, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simp, by simpa using e⟩, ih⟩
    · simp [locals.maximal]

theorem coalesce_bounds (l : List BValType) :
    (Binary.coalesceLocals l).length ≤ l.length ∧
      ∀ p ∈ Binary.coalesceLocals l, p.1 ≤ l.length ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [Binary.coalesceLocals]
  | cons t ts ih =>
    simp only [Binary.coalesceLocals]
    split
    · rename_i n t' rest h
      rw [h] at ih
      obtain ⟨ih₁, ih₂⟩ := ih
      split
      · rename_i e
        have : t = t' := by simpa using e
        subst this
        refine ⟨by simp at ih₁ ⊢; omega, fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · have := (ih₂ (n, t) (by simp)).1
          exact ⟨by simp; omega, by simp⟩
        · have := ih₂ p (by simp [hp])
          exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
      · refine ⟨by simp at ih₁ ⊢; omega, fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp
        · have := ih₂ (n, t') (by simp)
          exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
        · have := ih₂ p (by simp [hp])
          exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
    · rename_i h
      refine ⟨by simp, fun p hp => ?_⟩
      simp at hp; subst hp; simp

theorem total_expand (runs : List (Nat × BValType)) :
    runs.foldl (fun a r => a + r.1) 0 = (runs.flatMap fun p => List.replicate p.1 p.2).length := by
  have : ∀ acc, runs.foldl (fun a r => a + r.1) acc =
      acc + (runs.flatMap fun p => List.replicate p.1 p.2).length := by
    induction runs with
    | nil => simp
    | cons r rs ih => intro acc; simp [ih]; omega
  simpa using this 0

theorem rb_locals (l : List BValType) (hn : l.length ≤ maxLocals) (hf : ∀ v ∈ l, Fits.valType v) :
    ∃ bs, Emits (Binary.vec (fun p => do Binary.u32 p.1 "local count"; Binary.valType p.2)
        (Binary.coalesceLocals l)) bs ∧ Reads locals bs (l, true) := by
  obtain ⟨hb₁, hb₂⟩ := coalesce_bounds l
  have hm : maxLocals < 2 ^ 32 := by decide
  obtain ⟨bs, e, r⟩ := rb_vec (fun p => do Binary.u32 p.1 "local count"; Binary.valType p.2)
    (do let n ← u32 "local count"; return (n, ← valType)) id (Binary.coalesceLocals l) "local run"
    (by omega) fun p hp => by
      obtain ⟨h₁, h₂⟩ := hb₂ p hp
      obtain ⟨bv, ev, rv⟩ := rb_valType p.2 (hf _ h₂)
      exact ⟨_, emits_seq (emits_u32 _ (by omega)) ev,
        reads_bind (reads_u32 _ (by omega)) (reads_bind_nil rv (reads_pure _))⟩
  refine ⟨bs, e, ?_⟩
  unfold locals
  refine reads_pos_bind fun _ => reads_bind_nil (by simpa using r) ?_
  rw [total_expand, coalesce_expand]
  simp only [show ¬ (l.length > maxLocals) by omega, ↓reduceIte]
  rw [coalesce_maximal]
  exact reads_pure _

/-! ## Imports -/

theorem rb_importDesc_after (d : ImportDesc) (hf : Fits.importDesc d) :
    ∃ b bs, Emits (Binary.importDesc d) (b :: bs) ∧
      (b.toNat = 0 ∨ b.toNat = 0x20 ∨ (1 ≤ b.toNat ∧ b.toNat ≤ 4)) ∧
      ∀ s, Reads (importDescAfter s b.toNat) bs d := by
  cases d with
  | func ex t =>
    have ht : t < 2 ^ 32 := hf
    refine ⟨(if ex then 0x20 else 0x00 : Nat).toUInt8, sleb t, ?_, ?_, fun s => ?_⟩
    · exact emits_seq (emits_byte _) (emits_sIdx _ ht)
    · cases ex <;> simp
    · cases ex <;> simp [importDescAfter] <;> exact reads_map (reads_u32_sleb _ ht)
  | table t =>
    obtain ⟨bs, e, r⟩ := rb_tableType t hf
    refine ⟨(1 : Nat).toUInt8, bs, emits_seq (emits_byte _) e, by simp, fun s => ?_⟩
    simp [importDescAfter]; exact reads_map r
  | memory l =>
    obtain ⟨bs, e, r⟩ := rb_limits true l hf
    refine ⟨(2 : Nat).toUInt8, bs, emits_seq (emits_byte _) e, by simp, fun s => ?_⟩
    simp [importDescAfter]; exact reads_map r
  | global g =>
    obtain ⟨bs, e, r⟩ := rb_globalType g hf
    refine ⟨(3 : Nat).toUInt8, bs, emits_seq (emits_byte _) e, by simp, fun s => ?_⟩
    simp [importDescAfter]; exact reads_map r
  | tag t =>
    have ht : t < 2 ^ 32 := hf
    refine ⟨(4 : Nat).toUInt8, (0 : Nat).toUInt8 :: sleb t,
      emits_seq (emits_byte _) (emits_seq (emits_byte _) (emits_sIdx _ ht)), by simp, fun s => ?_⟩
    simp [importDescAfter]
    exact reads_pos_bind fun _ => reads_readByte_bind _ _ (by simp; exact reads_map (reads_u32_sleb _ ht))

theorem rb_importDesc (d : ImportDesc) (hf : Fits.importDesc d) :
    ∃ bs, Emits (Binary.importDesc d) bs ∧ Reads importDesc bs d := by
  obtain ⟨b, bs, e, _, r⟩ := rb_importDesc_after d hf
  exact ⟨_, e, reads_pos_bind fun s => reads_readByte_bind _ b (r s)⟩

theorem rb_importEntry (e : Binary.ImportEntry) (hf : Fits.importEntry e) :
    ∃ bs, Emits (Binary.importEntry e) bs ∧
      Reads importEntry bs (some (entryImports e, Norm.importGroup e), [], []) := by
  cases e with
  | single i =>
    obtain ⟨hm, hn, hd⟩ := hf
    obtain ⟨bm, em, rm⟩ := rb_name _ hm
    obtain ⟨bn, en, rn⟩ := rb_name _ hn
    obtain ⟨b, bs, ed, hb, rd⟩ := rb_importDesc_after _ hd
    refine ⟨bm ++ (bn ++ b :: bs), ?_, ?_⟩
    · simpa [Binary.importEntry] using emits_seq em (emits_seq en ed)
    · unfold importEntry
      refine reads_pos_bind fun _ => reads_bind rm (reads_bind rn (reads_pos_bind fun p => ?_))
      refine reads_readByte_bind _ b ?_
      simp only [show ¬ (b.toNat = 0x7F ∨ b.toNat = 0x7E) by omega, ↓reduceIte]
      exact reads_bind_nil (rd p) (reads_pure_eq (by simp [entryImports, Norm.importGroup]))
  | byModule m items =>
    obtain ⟨hm, hne, hl, hits, hsh⟩ := hf
    obtain ⟨bm, em, rm⟩ := rb_name _ hm
    obtain ⟨b0, e0, r0⟩ := rb_name "" (by decide)
    obtain ⟨bi, ei, ri⟩ := rb_vec (fun x => match x with | (n, d) => do Binary.name n; Binary.importDesc d)
      (do let f ← name; return (f, ← importDesc)) id items "import" hl fun x hx => by
        obtain ⟨hn, hd⟩ := hits x hx
        obtain ⟨bn, en, rn⟩ := rb_name _ hn
        obtain ⟨bd, ed, rd⟩ := rb_importDesc _ hd
        exact ⟨_, emits_seq en ed, reads_bind rn (reads_bind_nil rd (reads_pure _))⟩
    refine ⟨bm ++ (b0 ++ ((0x7F : Nat).toUInt8 :: bi)), ?_, ?_⟩
    · simpa [Binary.importEntry] using emits_seq em (emits_seq e0 (emits_seq (emits_byte 0x7F) ei))
    · unfold importEntry
      refine reads_pos_bind fun _ => reads_bind rm (reads_bind r0 (reads_pos_bind fun p => ?_))
      refine reads_readByte_bind _ _ ?_
      simp only [List.map_id] at ri
      obtain ⟨⟨n₀, d₀⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp
      refine reads_bind_nil ri (reads_pure_eq ?_)
      have hs : (!rest.isEmpty && rest.all fun x => x.2 == d₀) = false := by
        cases rest with
        | nil => rfl
        | cons q rest =>
          have := hsh (by simp)
          simp at this ⊢
          intro h
          exact this (by simpa using h)
      simp [hs, entryImports, Norm.importGroup]
  | byModuleAndDesc m d names =>
    obtain ⟨hm, hne, hl, hd, hns⟩ := hf
    obtain ⟨bm, em, rm⟩ := rb_name _ hm
    obtain ⟨b0, e0, r0⟩ := rb_name "" (by decide)
    obtain ⟨bd, ed, rd⟩ := rb_importDesc _ hd
    obtain ⟨bn, en, rn⟩ := rb_vec Binary.name name id names "import name" hl fun n hn =>
      rb_name n (hns n hn)
    refine ⟨bm ++ (b0 ++ ((0x7E : Nat).toUInt8 :: (bd ++ bn))), ?_, ?_⟩
    · simpa [Binary.importEntry] using
        emits_seq em (emits_seq e0 (emits_seq (emits_byte 0x7E) (emits_seq ed en)))
    · unfold importEntry
      refine reads_pos_bind fun _ => reads_bind rm (reads_bind r0 (reads_pos_bind fun p => ?_))
      refine reads_readByte_bind _ _ ?_
      simp only [List.map_id] at rn
      simp
      refine reads_bind rd (reads_bind_nil rn ?_)
      obtain ⟨n₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      cases rest <;> simp [entryImports, Norm.importGroup] <;> exact reads_pure _

theorem rb_importSection (es : List Binary.ImportEntry) (hl : es.length < 2 ^ 32)
    (h : ∀ e ∈ es, Fits.importEntry e) :
    ∃ bs, Emits (Binary.vec Binary.importEntry es) bs ∧ Reads (vec importEntry "import") bs
      (es.map fun e => (some (entryImports e, Norm.importGroup e), [], [])) :=
  rb_vec _ _ _ es _ hl fun e he => rb_importEntry e (h e he)

/-! ## Tables -/

theorem reads_peek_bind {α : Type} {f : Option Nat → Dec α} {b : UInt8} {bs : List UInt8} {a : α}
    (h : Reads (f (some b.toNat)) (b :: bs) a) : Reads (peekByte? >>= f) (b :: bs) a := by
  intro c rest hp hc
  obtain ⟨hlt, hb⟩ := reads_cons_eq (by simpa using hc)
  have := h c rest hp hc
  simpa [peekByte?, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hlt, hb] using this

theorem rb_table_noInit (t : TableType Nat) (hf : Fits.tableType t) :
    ∃ bs, Emits (Binary.tableType t) bs ∧ Reads table bs { type := t } := by
  obtain ⟨b, bs, e, rd⟩ := rb_refType_after t.reftype hf.1
  have hb := (rd 0).2
  obtain ⟨bl, el, rl⟩ := rb_limits false t.limits hf.2
  refine ⟨b :: bs ++ bl, by simpa [Binary.tableType] using emits_seq e el, ?_⟩
  unfold table
  refine reads_peek_bind ?_
  have : (some b.toNat == some 0x40) = false := by simp; omega
  simp only [this]
  simp
  have rr : Reads refType (b :: bs) t.reftype :=
    reads_pos_bind fun s => reads_readByte_bind _ b (rd s).1
  have rt : Reads tableType ((b :: bs) ++ bl) t := by
    unfold tableType; exact reads_bind rr (reads_bind_nil rl (reads_pure _))
  exact reads_map (reads_congr rt (by simp))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

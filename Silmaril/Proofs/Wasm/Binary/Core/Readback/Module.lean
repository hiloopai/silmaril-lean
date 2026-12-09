module

public import Silmaril.Proofs.Wasm.Binary.Core.Readback.Instructions

public section

/-! # Read-back of module entries, sections and whole modules -/

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binary.Core.Decode

theorem expr_ne_nil {F : Forms} {b : Bytes} {e : Wasm.Expr} (h : Expr F b e) : b ≠ [] := by
  cases h; simp

theorem un_ne_nil {N : Nat} {b : Bytes} {n : Nat} (h : UN N b n) : b ≠ [] := by
  rintro rfl; exact UN.ne_nil h

theorem rb_pure_bind {α β : Type} {a : α} {f : α → DecodeM β} {bs : Bytes} {b : β}
    (h : ReadsBack (f a) bs b) : ReadsBack ((Pure.pure a : DecodeM α) >>= f) bs b :=
  rb_congr (rb_bind (rb_pure a) h) (List.nil_append _)

theorem remaining_run (c : Cursor) : remaining.run c = .ok (c.bytes.size - c.pos, c) := rfl

/-! ## Entries -/

theorem global_complete {F : Forms} : Complete (Global F) readGlobal := by
  intro bs a h
  cases h with
  | mk h he =>
    cases h with
    | mk ht hm =>
      unfold readGlobal
      simp only [List.append_assoc]
      cases hm
      · exact rb_bind (valType_complete ht) (rb_bind (readByte_readsBack 0x00)
          (rb_pure_bind (rb_bind_nil (readExpr_complete he) (rb_pure _))))
      · exact rb_bind (valType_complete ht) (rb_bind (readByte_readsBack 0x01)
          (rb_pure_bind (rb_bind_nil (readExpr_complete he) (rb_pure _))))

theorem global_ne_nil {F : Forms} {b : Bytes} {g : Wasm.Global} (h : Global F b g) : b ≠ [] := by
  cases h with
  | mk h _ => cases h with
    | mk ht _ => exact fun e => valType_ne_nil ht (by simp_all)

/-- The first byte of a reference type. -/
theorem refType_head {F : Forms} {b : Bytes} {t : Wasm.RefType} (h : RefType F b t) :
    ∃ n tl, b = n :: tl ∧ (n.toNat = 0x63 ∨ n.toNat = 0x64 ∨ (0x69 ≤ n.toNat ∧ n.toNat ≤ 0x74)) := by
  cases h with
  | null => exact ⟨_, _, rfl, by decide⟩
  | nonNull => exact ⟨_, _, rfl, by decide⟩
  | abs h => cases h <;> exact ⟨_, [], rfl, by decide⟩

theorem table_complete {F : Forms} : Complete (Table F) readTable := by
  intro bs a h
  cases h with
  | implicit h =>
    cases h with
    | mk hr hl =>
      obtain ⟨n, tl, he, hn⟩ := refType_head hr
      unfold readTable
      rw [he, List.cons_append]
      refine rb_peek ?_
      have hne : n ≠ 0x40 := fun e => by subst e; simp at hn
      have h40 : ¬ ((some n == some (0x40 : UInt8)) = true) := by simpa using hne
      rw [ite_eq_right h40, ← List.cons_append, ← he]
      exact rb_bind_nil (tableType_complete (.mk hr hl)) (rb_pure _)
  | explicit _ h he =>
    unfold readTable
    simp only [List.cons_append, List.nil_append]
    refine rb_peek ?_
    rw [ite_eq_left (by decide)]
    refine rb_bind (readByte_readsBack 0x40) (rb_bind (readByte_readsBack 0x00) ?_)
    simp only [beq_self_eq_true, ↓reduceIte]
    exact rb_bind (tableType_complete h) (rb_bind_nil (readExpr_complete he) (rb_pure _))

theorem table_ne_nil {F : Forms} {b : Bytes} {t : Wasm.Table} (h : Table F b t) : b ≠ [] := by
  cases h with
  | implicit h =>
    cases h with
    | mk hr _ =>
      obtain ⟨n, tl, rfl, -⟩ := refType_head hr
      simp
  | explicit => simp

theorem memType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.MemoryType} (h : MemType F b t) :
    b ≠ [] := by
  cases h with
  | mk h => cases h <;> simp

theorem tagType_ne_nil {b : Bytes} {t : Wasm.TagType} (h : TagType b t) : b ≠ [] := by
  cases h; simp

theorem import_ne_nil {F : Forms} {b : Bytes} {i : Wasm.Import} (h : Import F b i) : b ≠ [] := by
  cases h with
  | mk h₁ _ _ =>
    obtain ⟨⟨hn, _⟩, _⟩ := h₁
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact un_ne_nil hn e.1.1.1

theorem export_ne_nil {b : Bytes} {x : Wasm.Export} (h : Export b x) : b ≠ [] := by
  cases h with
  | mk h₁ _ =>
    obtain ⟨⟨hn, _⟩, _⟩ := h₁
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact un_ne_nil hn e.1.1

theorem recType_ne_nil {F : Forms} {b : Bytes} {t : Wasm.RecType} (h : RecType F b t) : b ≠ [] := by
  cases h with
  | group => simp
  | single h => exact subType_ne_nil h

theorem readByteVec_complete {bs xs : Bytes} (h : ByteVec bs xs) :
    ReadsBack readData.readByteVec bs xs.toByteArray := by
  obtain ⟨hn, hs⟩ := h
  cases seq_byte_eq hs
  intro c rest hp hc
  rw [List.append_assoc] at hc
  unfold readData.readByteVec
  rw [StateT.run_bind, readCount_run hn hp hc (by simp), ok_bind,
    readBytes_readsBack _ (pos_advance hp hc) (rest_advance hc)]
  simp only [List.length_append, Nat.add_assoc]

theorem toByteArray_eq_dataBytes (bs : Bytes) : bs.toByteArray = dataBytes bs :=
  ByteArray.ext (Array.ext' (by simp [dataBytes]))

theorem data_complete {F : Forms} : Complete (Data F) readData := by
  intro bs a h
  cases h with
  | k0 hk he hb =>
    unfold readData
    simp only [List.append_assoc]
    refine rb_bind (readU_complete (by decide) hk) ?_
    rw [← toByteArray_eq_dataBytes]
    exact rb_bind (readExpr_complete he) (rb_bind_nil (readByteVec_complete hb) (rb_pure _))
  | k1 _ hk hb =>
    unfold readData
    refine rb_bind (readU_complete (by decide) hk) ?_
    rw [← toByteArray_eq_dataBytes]
    exact rb_bind_nil (readByteVec_complete hb) (rb_pure _)
  | k2 _ hk hx he hb =>
    unfold readData
    simp only [List.append_assoc]
    refine rb_bind (readU_complete (by decide) hk) ?_
    rw [← toByteArray_eq_dataBytes]
    exact rb_bind (readIdx_complete hx) (rb_bind (readExpr_complete he)
      (rb_bind_nil (readByteVec_complete hb) (rb_pure _)))

theorem data_ne_nil {F : Forms} {b : Bytes} {d : Wasm.Data} (h : Data F b d) : b ≠ [] := by
  cases h <;> (intro e; simp only [List.append_eq_nil_iff] at e) <;>
    first
    | exact un_ne_nil ‹U32 _ 0› (by simp_all)
    | exact un_ne_nil ‹U32 _ 1› (by simp_all)
    | exact un_ne_nil ‹U32 _ 2› (by simp_all)

theorem funcInits_complete {bs : Bytes} {ys : List FuncIdx} (h : Vec Index bs ys) :
    ReadsBack readElem.funcInits ([0x00] ++ bs) (refFuncs ys) := by
  unfold readElem.funcInits
  refine rb_bind (readByte_readsBack 0x00) ?_
  simp only [beq_self_eq_true, ↓reduceIte]
  exact rb_bind_nil (readVec_complete readIdx_complete index_ne_nil h) (rb_pure _)

theorem elem_complete {F : Forms} : Complete (Elem F) readElem := by
  intro bs a h
  cases h with
  | k0 hk he hy =>
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (readExpr_complete he)
      (rb_bind_nil (readVec_complete readIdx_complete index_ne_nil hy) (rb_pure _)))
  | k1 _ hk hr hy =>
    cases hr
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind_nil (funcInits_complete hy) (rb_pure _))
  | k2 _ hk hx he hr hy =>
    cases hr
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (readIdx_complete hx)
      (rb_bind (readExpr_complete he) (rb_bind_nil (funcInits_complete hy) (rb_pure _))))
  | k3 _ hk hr hy =>
    cases hr
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind_nil (funcInits_complete hy) (rb_pure _))
  | k4 _ hk he hes =>
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (readExpr_complete he)
      (rb_bind_nil (readVec_complete readExpr_complete expr_ne_nil hes) (rb_pure _)))
  | k5 _ hk hr hes =>
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (refType_complete hr)
      (rb_bind_nil (readVec_complete readExpr_complete expr_ne_nil hes) (rb_pure _)))
  | k6 _ hk hx he hr hes =>
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (readIdx_complete hx)
      (rb_bind (readExpr_complete he) (rb_bind (refType_complete hr)
        (rb_bind_nil (readVec_complete readExpr_complete expr_ne_nil hes) (rb_pure _)))))
  | k7 _ hk hr hes =>
    unfold readElem
    simp only [List.append_assoc]
    exact rb_bind (readU_complete (by decide) hk) (rb_bind (refType_complete hr)
      (rb_bind_nil (readVec_complete readExpr_complete expr_ne_nil hes) (rb_pure _)))

theorem elem_ne_nil {F : Forms} {b : Bytes} {e : Wasm.Elem} (h : Elem F b e) : b ≠ [] := by
  cases h <;> (intro e; simp only [List.append_eq_nil_iff] at e) <;>
    exact un_ne_nil (by assumption) (by simp_all)

/-! ## Code entries -/

/-- One group of locals as the decoder reads it: a count and a value type. -/
def LocalGroup (F : Forms) (b : Bytes) (p : Nat × Wasm.ValType) : Prop :=
  ∃ bn bt, b = bn ++ bt ∧ U32 bn p.1 ∧ ValType F bt p.2

theorem localGroup_complete {F : Forms} :
    Complete (LocalGroup F) (do
      let n ← readU 32
      let t ← readValType
      pure (n, t)) := by
  rintro b ⟨n, t⟩ ⟨bn, bt, rfl, hn, ht⟩
  exact rb_bind (readU_complete (by decide) hn) (rb_bind_nil (valType_complete ht) (rb_pure _))

theorem localGroup_ne_nil {F : Forms} {b : Bytes} {p : Nat × Wasm.ValType}
    (h : LocalGroup F b p) : b ≠ [] := by
  obtain ⟨bn, bt, rfl, hn, -⟩ := h
  intro e
  exact un_ne_nil hn (List.append_eq_nil_iff.mp e).1

theorem locals_groups {F : Forms} {b : Bytes} {lss : List (List Wasm.ValType)}
    (h : Vec (Locals F) b lss) :
    ∃ ps, Vec (LocalGroup F) b ps ∧ ps.map (fun p => List.replicate p.1 p.2) = lss := by
  obtain ⟨hn, hs⟩ := h
  suffices ∀ {b lss}, Seq (Locals F) b lss →
      ∃ ps, Seq (LocalGroup F) b ps ∧ ps.map (fun p => List.replicate p.1 p.2) = lss by
    obtain ⟨ps, hps, rfl⟩ := this hs
    exact ⟨ps, .mk (by simpa using hn) hps, rfl⟩
  intro b lss h
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons hg _ ih =>
    obtain ⟨ps, hps, rfl⟩ := ih
    cases hg with
    | @mk bn bt n t hn ht => exact ⟨(n, t) :: ps, .cons ⟨bn, bt, rfl, hn, ht⟩ hps, rfl⟩

theorem foldl_add_length (ps : List (Nat × Wasm.ValType)) (k : Nat) :
    ps.foldl (fun s p => s + p.1) k = k + (ps.flatMap fun p => List.replicate p.1 p.2).length := by
  induction ps generalizing k with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, ih, List.flatMap_cons, List.length_append,
      List.length_replicate]; omega

/-- A code entry is read back when its function has at most `maxLocals` locals (the
decoder's implementation limit; the format allows up to `2 ^ 32 - 1`). -/
theorem code_complete {F : Forms} {b : Bytes} {code : List Wasm.ValType × Wasm.Expr}
    (h : Code F b code) (hmax : code.1.length ≤ maxLocals) : ReadsBack readCode b code := by
  obtain ⟨hl, hlen, hf⟩ := h
  rename_i bl c len
  obtain ⟨hv, he, -⟩ := hf
  rename_i bv be lss e
  obtain ⟨ps, hps, rfl⟩ := locals_groups hv
  intro cur rest hp hc
  have hc₁ : cur.rest = bl ++ (bv ++ be ++ rest) := by simp [hc]
  unfold readCode
  rw [StateT.run_bind, readU_complete (by decide) hl hp hc₁, ok_bind]
  have hp₁ := pos_advance hp hc₁
  have hr₁ := remaining_eq (rest_advance hc₁)
  rw [StateT.run_bind, remaining_run, ok_bind]
  simp only [List.length_append] at hr₁
  have hle : len ≤ cur.bytes.size - (cur.pos + bl.length) := by
    rw [hr₁, hlen]; simp
  simp only [hle, ↓reduceIte, StateT.run_bind]
  have hc₂ : ({ cur with pos := cur.pos + bl.length } : Cursor).rest = bv ++ (be ++ rest) := by
    rw [rest_advance hc₁, List.append_assoc]
  rw [readVec_complete localGroup_complete localGroup_ne_nil hps hp₁ hc₂, ok_bind]
  have hmax' : List.foldl (fun s p => s + p.1) 0 ps ≤ maxLocals := by
    rw [foldl_add_length]
    simpa [List.flatten, List.flatMap] using hmax
  have hp₂ := pos_advance hp₁ hc₂
  have hc₃ := rest_advance hc₂
  simp only [hmax', ↓reduceIte, StateT.run_bind]
  rw [readExpr_complete he hp₂ hc₃, ok_bind, remaining_run, ok_bind]
  have hr₃ := remaining_eq (rest_advance hc₃)
  dsimp only at hr₃ hr₁ hp₁ hp₂ hle ⊢
  simp only [List.length_append] at hlen hr₁ hp₂
  rw [ite_eq_left (by simp only [beq_iff_eq]; omega)]
  simp [Nat.add_assoc, List.flatMap]
  rfl

/-! ## Custom sections -/

theorem readCustom_readsBack {bn r : Bytes} {nm : String} (h : Name bn nm) :
    ReadsBack (readCustom (bn ++ r).length) (bn ++ r) () := by
  intro c rest hp hc
  rw [List.append_assoc] at hc
  unfold readCustom
  simp only [StateT.run_bind, remaining_run, ok_bind]
  rw [readName_complete h hp hc, ok_bind]
  have hp₁ := pos_advance hp hc
  have hr₀ := remaining_eq hc
  have hr₁ := remaining_eq (rest_advance hc)
  dsimp only at hr₁ hp₁ ⊢
  simp only [List.length_append] at hr₀ hr₁ ⊢
  have hused : c.bytes.size - c.pos - (c.bytes.size - (c.pos + bn.length)) = bn.length := by omega
  rw [hused, ite_eq_left (by omega)]
  have hsub : bn.length + r.length - bn.length = r.length := by omega
  rw [hsub, StateT.run_bind, readBytes_readsBack r hp₁ (rest_advance hc), ok_bind]
  simp [Nat.add_assoc]
  rfl

/-! ## The section loop -/

/-- The section loop of `readModule` runs through the bytes `b`, taking the last section rank
and the sections read from `last, s` to `last', s'`. -/
def Steps (b : Bytes) (last : Nat) (s : Sections) (last' : Nat) (s' : Sections) : Prop :=
  ∀ (fuel : Nat) (c : Cursor) (rest : Bytes), c.pos ≤ c.bytes.size → c.rest = b ++ rest →
    (b ++ rest).length ≤ fuel →
    ∃ fuel', rest.length ≤ fuel' ∧
      (readModule.go fuel last s).run c =
        (readModule.go fuel' last' s').run { c with pos := c.pos + b.length }

theorem steps_nil {last : Nat} {s : Sections} : Steps [] last s last s := by
  intro fuel c rest _ _ hf
  exact ⟨fuel, by simpa using hf, by simp⟩

theorem steps_append {b b' : Bytes} {l l' l'' : Nat} {s s' s'' : Sections}
    (h : Steps b l s l' s') (h' : Steps b' l' s' l'' s'') : Steps (b ++ b') l s l'' s'' := by
  intro fuel c rest hp hc hf
  rw [List.append_assoc] at hc hf
  obtain ⟨fuel₁, hf₁, e₁⟩ := h fuel c (b' ++ rest) hp hc hf
  obtain ⟨fuel₂, hf₂, e₂⟩ := h' fuel₁ _ rest (pos_advance hp hc) (rest_advance hc) hf₁
  refine ⟨fuel₂, hf₂, e₁.trans (e₂.trans ?_)⟩
  simp [Nat.add_assoc]

theorem go_end {fuel last : Nat} {s : Sections} {c : Cursor}
    (hc : c.rest = []) : (readModule.go fuel last s).run c = .ok (s, c) := by
  have hr := remaining_eq hc
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [readModule.go]
    simp only [StateT.run_bind, remaining_run, ok_bind]
    simp at hr
    simp [hr]
    rfl

/-- One section: its id byte, its size and its contents. -/
theorem go_step {fuel last : Nat} {s : Sections} {c : Cursor} {rest lb body : Bytes} {id : UInt8}
    {len : Nat} (hp : c.pos ≤ c.bytes.size) (hc : c.rest = [id] ++ lb ++ body ++ rest)
    (hl : U32 lb len) (hlen : len = body.length) :
    (readModule.go (fuel + 1) last s).run c =
      (if id.toNat == 0 then do
          readCustom len
          readModule.go fuel last s
        else do
          if last < sectionRank id.toNat then do
            let s ← readSectionBody id.toNat s
            let r ← remaining
            if (body.length + rest.length - r == len) = true then
              readModule.go fuel (sectionRank id.toNat) s
            else do
              decodeError (toString "section " ++ toString id.toNat ++ toString " size mismatch")
              readModule.go fuel (sectionRank id.toNat) s
          else do
            decodeError (toString "section " ++ toString id.toNat ++
              toString " out of order or repeated")
            let s ← readSectionBody id.toNat s
            let r ← remaining
            if (body.length + rest.length - r == len) = true then
              readModule.go fuel (sectionRank id.toNat) s
            else do
              decodeError (toString "section " ++ toString id.toNat ++ toString " size mismatch")
              readModule.go fuel (sectionRank id.toNat) s).run
        { c with pos := c.pos + 1 + lb.length } := by
  have hr := remaining_eq hc
  simp only [List.length_append, List.length_singleton] at hr
  rw [readModule.go]
  simp only [StateT.run_bind, remaining_run, ok_bind]
  rw [show (c.bytes.size - c.pos == 0) = false by simp; omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hc₁ : c.rest = [id] ++ (lb ++ (body ++ rest)) := by simp [hc]
  rw [StateT.run_bind, readByte_run (t := lb ++ (body ++ rest)) (by simpa using hc₁), ok_bind]
  have hc₂ : ({ c with pos := c.pos + 1 } : Cursor).rest = lb ++ (body ++ rest) :=
    rest_advance (bs := [id]) hc₁
  have hp₂ : c.pos + 1 ≤ c.bytes.size := by omega
  rw [StateT.run_bind, readU_complete (by decide) hl hp₂ hc₂, ok_bind]
  have hr₂ := remaining_eq (rest_advance hc₂)
  dsimp only at hr₂ ⊢
  simp only [StateT.run_bind, remaining_run, ok_bind]
  simp only [List.length_append] at hr₂
  rw [hr₂, ite_eq_left (by omega)]

theorem steps_custom {b : Bytes} {last : Nat} {s : Sections} (h : CustomSec b) :
    Steps b last s last s := by
  obtain ⟨xs, h⟩ := h
  cases h with
  | empty => exact steps_nil
  | @mk lb c len _ hl hlen hc =>
    obtain ⟨r, hn⟩ := hc
    rename_i bn nm
    intro fuel cur rest hp hcur hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 :=
      ⟨fuel - 1, by simp only [List.length_append, List.length_singleton] at hf; omega⟩
    refine ⟨fuel, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hf; omega
    rw [go_step hp hcur hl hlen]
    simp only [show ((0 : UInt8).toNat == 0) = true from rfl, ↓reduceIte, StateT.run_bind]
    have hcur' : cur.rest = ([0] ++ lb) ++ ((bn ++ r) ++ rest) := by simpa [List.append_assoc] using hcur
    have hk : cur.pos + 1 + lb.length = cur.pos + ([0] ++ lb).length := by simp; omega
    have hc₁ : ({ cur with pos := cur.pos + 1 + lb.length } : Cursor).rest = (bn ++ r) ++ rest := by
      rw [hk]; exact rest_advance hcur'
    have hp₁ : cur.pos + 1 + lb.length ≤ cur.bytes.size := by
      rw [hk]; exact pos_advance hp hcur'
    rw [hlen, readCustom_readsBack hn hp₁ hc₁, ok_bind]
    simp only [List.length_append, List.length_singleton]
    congr 2
    omega

theorem steps_customs {b : Bytes} {last : Nat} {s : Sections} (h : Customs b) :
    Steps b last s last s := by
  induction h with
  | nil => exact steps_nil
  | cons hc _ ih => exact steps_append (steps_custom hc) ih

/-- A non-custom section: absent (no step), or read by `readSectionBody`. -/
theorem steps_section {α : Type} {N : UInt8} {G : Bytes → List α → Prop} {b : Bytes}
    {xs : List α} {last : Nat} {s : Sections} {upd : List α → Sections}
    (hN : N.toNat ≠ 0) (hrank : last < sectionRank N.toNat)
    (hbody : ∀ c xs, G c xs → ReadsBack (readSectionBody N.toNat s) c (upd xs))
    (hempty : upd [] = s) (h : Section N G b xs) :
    ∃ last', last' ≤ sectionRank N.toNat ∧ Steps b last s last' (upd xs) := by
  cases h with
  | empty => exact ⟨last, Nat.le_of_lt hrank, hempty ▸ steps_nil⟩
  | @mk lb body len _ hl hlen hg =>
    refine ⟨sectionRank N.toNat, Nat.le_refl _, ?_⟩
    intro fuel cur rest hp hcur hf
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 :=
      ⟨fuel - 1, by simp only [List.length_append, List.length_singleton] at hf; omega⟩
    refine ⟨fuel, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hf; omega
    rw [go_step hp hcur hl hlen]
    have hN' : (N.toNat == 0) = false := by simpa using hN
    simp only [hN', Bool.false_eq_true, ↓reduceIte, hrank, StateT.run_bind]
    have hcur' : cur.rest = ([N] ++ lb) ++ (body ++ rest) := by simpa [List.append_assoc] using hcur
    have hk : cur.pos + 1 + lb.length = cur.pos + ([N] ++ lb).length := by simp; omega
    have hc₁ : ({ cur with pos := cur.pos + 1 + lb.length } : Cursor).rest = body ++ rest := by
      rw [hk]; exact rest_advance hcur'
    have hp₁ : cur.pos + 1 + lb.length ≤ cur.bytes.size := by
      rw [hk]; exact pos_advance hp hcur'
    rw [hbody _ _ hg hp₁ hc₁, ok_bind, remaining_run, ok_bind]
    have hr := remaining_eq (rest_advance hc₁)
    dsimp only at hr ⊢
    rw [hr, ite_eq_left (by simp; omega)]
    simp only [List.length_append, List.length_singleton]
    congr 2
    omega

/-! ## Section bodies -/

/-- A code entry whose function has at most `maxLocals` locals. -/
def CodeLim (F : Forms) (b : Bytes) (code : List Wasm.ValType × Wasm.Expr) : Prop :=
  Code F b code ∧ code.1.length ≤ maxLocals

theorem codeLim_complete {F : Forms} : Complete (CodeLim F) readCode :=
  fun _ _ h => code_complete h.1 h.2

theorem codeLim_ne_nil {F : Forms} {b : Bytes} {code : List Wasm.ValType × Wasm.Expr}
    (h : CodeLim F b code) : b ≠ [] := by
  obtain ⟨⟨hl, _, _⟩, _⟩ := h
  intro e
  exact un_ne_nil hl (List.append_eq_nil_iff.mp e).1

theorem vec_codeLim {F : Forms} {b : Bytes} {codes : List (List Wasm.ValType × Wasm.Expr)}
    (h : Vec (Code F) b codes) (hmax : ∀ c ∈ codes, c.1.length ≤ maxLocals) :
    Vec (CodeLim F) b codes := by
  obtain ⟨hn, hs⟩ := h
  refine .mk hn ?_
  clear hn
  induction hs with
  | nil => exact .nil
  | cons hg _ ih =>
    exact .cons ⟨hg, hmax _ (List.mem_cons_self ..)⟩
      (ih fun c hc => hmax c (List.mem_cons_of_mem _ hc))

theorem body_types {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.RecType}
    (h : Vec (RecType F) c xs) : ReadsBack (readSectionBody (1 : UInt8).toNat s) c
      { s with types := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete recType_complete recType_ne_nil h) (rb_pure _)

theorem body_imports {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.Import}
    (h : Vec (Import F) c xs) : ReadsBack (readSectionBody (2 : UInt8).toNat s) c
      { s with imports := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete import_complete import_ne_nil h) (rb_pure _)

theorem body_funcs {s : Sections} {c : Bytes} {xs : List TypeIdx}
    (h : Vec Index c xs) : ReadsBack (readSectionBody (3 : UInt8).toNat s) c
      { s with funcTypes := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete readIdx_complete index_ne_nil h) (rb_pure _)

theorem body_tables {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.Table}
    (h : Vec (Table F) c xs) : ReadsBack (readSectionBody (4 : UInt8).toNat s) c
      { s with tables := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete table_complete table_ne_nil h) (rb_pure _)

theorem body_mems {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.MemoryType}
    (h : Vec (Mem F) c xs) : ReadsBack (readSectionBody (5 : UInt8).toNat s) c
      { s with memories := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete memType_complete memType_ne_nil h) (rb_pure _)

theorem body_tags {s : Sections} {c : Bytes} {xs : List Wasm.TagType}
    (h : Vec Tag c xs) : ReadsBack (readSectionBody (13 : UInt8).toNat s) c
      { s with tags := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete tagType_complete tagType_ne_nil h) (rb_pure _)

theorem body_globals {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.Global}
    (h : Vec (Global F) c xs) : ReadsBack (readSectionBody (6 : UInt8).toNat s) c
      { s with globals := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete global_complete global_ne_nil h) (rb_pure _)

theorem body_exports {s : Sections} {c : Bytes} {xs : List Wasm.Export}
    (h : Vec Export c xs) : ReadsBack (readSectionBody (7 : UInt8).toNat s) c
      { s with exports := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete export_complete export_ne_nil h) (rb_pure _)

theorem body_start {s : Sections} {c : Bytes} {xs : List FuncIdx}
    (h : Start c xs) : ReadsBack (readSectionBody (8 : UInt8).toNat s) c
      { s with start := xs.head? } := by
  cases h with
  | mk h =>
    unfold readSectionBody
    exact rb_bind_nil (readIdx_complete h) (rb_pure _)

theorem body_elems {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.Elem}
    (h : Vec (Elem F) c xs) : ReadsBack (readSectionBody (9 : UInt8).toNat s) c
      { s with elems := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete elem_complete elem_ne_nil h) (rb_pure _)

theorem body_dataCount {s : Sections} {c : Bytes} {xs : List Nat}
    (h : DataCnt c xs) : ReadsBack (readSectionBody (12 : UInt8).toNat s) c
      { s with dataCount := xs.head? } := by
  cases h with
  | mk h =>
    unfold readSectionBody
    exact rb_bind_nil (readU_complete (by decide) h) (rb_pure _)

theorem body_code {F : Forms} {s : Sections} {c : Bytes}
    {xs : List (List Wasm.ValType × Wasm.Expr)} (h : Vec (CodeLim F) c xs) :
    ReadsBack (readSectionBody (10 : UInt8).toNat s) c { s with code := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete codeLim_complete codeLim_ne_nil h) (rb_pure _)

theorem body_data {F : Forms} {s : Sections} {c : Bytes} {xs : List Wasm.Data}
    (h : Vec (Data F) c xs) : ReadsBack (readSectionBody (11 : UInt8).toNat s) c
      { s with data := xs } := by
  unfold readSectionBody
  exact rb_bind_nil (readVec_complete data_complete data_ne_nil h) (rb_pure _)

/-! ## Modules -/

/-- One more non-custom section, then custom sections, after a run of the loop from the
start. -/
theorem steps_chain {α : Type} {N : UInt8} {G : Bytes → List α → Prop} {p b cs : Bytes}
    {xs : List α} {l r : Nat} {s : Sections} {upd : List α → Sections}
    (hst : Steps p 0 {} l s) (hl : l ≤ r) (hr : r < sectionRank N.toNat) (hN : N.toNat ≠ 0)
    (hbody : ∀ c xs, G c xs → ReadsBack (readSectionBody N.toNat s) c (upd xs))
    (hempty : upd [] = s) (h : Section N G b xs) (hcs : Customs cs) :
    ∃ l', l' ≤ sectionRank N.toNat ∧ Steps (p ++ b ++ cs) 0 {} l' (upd xs) := by
  obtain ⟨l', hl', st⟩ := steps_section (G := G) (upd := upd) (last := l) hN (by omega) hbody hempty h
  exact ⟨l', hl', steps_append (steps_append hst st) (steps_customs hcs)⟩

theorem zipFuncs_bound {xs : List TypeIdx} {codes : List (List Wasm.ValType × Wasm.Expr)}
    (hlen : xs.length = codes.length)
    (h : ∀ f ∈ zipFuncs xs codes, f.locals.length ≤ maxLocals) :
    ∀ c ∈ codes, c.1.length ≤ maxLocals := by
  induction xs generalizing codes with
  | nil =>
    cases codes with
    | nil => simp
    | cons => simp at hlen
  | cons x xs ih =>
    cases codes with
    | nil => simp at hlen
    | cons c cs =>
      intro c' hc'
      simp only [zipFuncs, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact h.1
      · exact ih (by simpa using hlen) h.2 c' hc'

theorem readHeader_readsBack : ReadsBack readHeader (magic ++ version) () := by
  unfold readHeader
  refine rb_congr (rb_bind (readBytes_readsBack (magic ++ version)) ?_) (List.append_nil _)
  rw [toByteArray_data]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact rb_pure ()

theorem tagSec_section {F : Forms} {b : Bytes} {ts : List Wasm.TagType} (h : TagSec F b ts) :
    Section 13 (Vec Tag) b ts := by
  cases h with
  | present _ h => exact h
  | absent => exact .empty

/-- The decoder reads back every module of the grammar whose functions have at most
`maxLocals` locals each. -/
theorem readModule_complete {F : Forms} {b : Bytes} {m : Wasm.Module} (h : Module F b m)
    (hmax : ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals) {c : Cursor}
    (hp : c.pos ≤ c.bytes.size) (hc : c.rest = b) :
    readModule.run c = .ok (m, { c with pos := c.pos + b.length }) := by
  cases h with
  | mk h₀ hty h₁ him h₂ hfn h₃ htb h₄ hme h₅ htg h₆ hgl h₇ hex h₈ hst h₉ hel h₁₀ hdc h₁₁ hco
      h₁₂ hda h₁₃ hcount hdataidx hfuncs =>
  rename_i c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ bty bim bfn btb bme btg bgl bex bst bel bdc bco bda types imports typeidxs tables mems
    tags globals exports start elems nopt codes data
  have hco' : Section 10 (Vec (CodeLim F)) bco codes := by
    cases hco with
    | empty => exact .empty
    | mk hl hlen hv => exact .mk hl hlen (vec_codeLim hv (zipFuncs_bound hfuncs hmax))
  obtain ⟨sxs, hst', rfl⟩ : ∃ xs, Section 8 Start bst xs ∧ start = xs.head? := by
    cases hst with
    | mk h => exact ⟨_, h, rfl⟩
  obtain ⟨ns, hdc', rfl⟩ : ∃ ns, Section 12 DataCnt bdc ns ∧ nopt = ns.head? := by
    cases hdc with
    | present _ h => exact ⟨_, h, rfl⟩
    | absent => exact ⟨[], .empty, rfl⟩
  have s0 : Steps _ 0 {} 0 {} := steps_customs h₀
  obtain ⟨l1, hl1, s1⟩ := steps_chain (N := 1) (G := Vec (RecType F)) s0 (Nat.le_refl 0) (by decide) (by decide)
    (fun _ _ h => body_types h) rfl hty h₁
  obtain ⟨l2, hl2, s2⟩ := steps_chain (N := 2) (G := Vec (Import F)) s1 hl1 (by decide) (by decide)
    (fun _ _ h => body_imports h) rfl him h₂
  obtain ⟨l3, hl3, s3⟩ := steps_chain (N := 3) (G := Vec (Index (k := .type_))) s2 hl2 (by decide) (by decide)
    (fun _ _ h => body_funcs h) rfl hfn h₃
  obtain ⟨l4, hl4, s4⟩ := steps_chain (N := 4) (G := Vec (Table F)) s3 hl3 (by decide) (by decide)
    (fun _ _ h => body_tables h) rfl htb h₄
  obtain ⟨l5, hl5, s5⟩ := steps_chain (N := 5) (G := Vec (Mem F)) s4 hl4 (by decide) (by decide)
    (fun _ _ h => body_mems h) rfl hme h₅
  obtain ⟨l6, hl6, s6⟩ := steps_chain (N := 13) (G := Vec Tag) s5 hl5 (by decide) (by decide)
    (fun _ _ h => body_tags h) rfl (tagSec_section htg) h₆
  obtain ⟨l7, hl7, s7⟩ := steps_chain (N := 6) (G := Vec (Global F)) s6 hl6 (by decide) (by decide)
    (fun _ _ h => body_globals h) rfl hgl h₇
  obtain ⟨l8, hl8, s8⟩ := steps_chain (N := 7) (G := Vec Export) s7 hl7 (by decide) (by decide)
    (fun _ _ h => body_exports h) rfl hex h₈
  obtain ⟨l9, hl9, s9⟩ := steps_chain (N := 8) (G := Start) s8 hl8 (by decide) (by decide)
    (fun _ _ h => body_start h) rfl hst' h₉
  obtain ⟨l10, hl10, s10⟩ := steps_chain (N := 9) (G := Vec (Elem F)) s9 hl9 (by decide) (by decide)
    (fun _ _ h => body_elems h) rfl hel h₁₀
  obtain ⟨l11, hl11, s11⟩ := steps_chain (N := 12) (G := DataCnt) s10 hl10 (by decide) (by decide)
    (fun _ _ h => body_dataCount h) rfl hdc' h₁₁
  obtain ⟨l12, hl12, s12⟩ := steps_chain (N := 10) (G := Vec (CodeLim F)) s11 hl11 (by decide) (by decide)
    (fun _ _ h => body_code h) rfl hco' h₁₂
  obtain ⟨l13, -, s13⟩ := steps_chain (N := 11) (G := Vec (Data F)) s12 hl12 (by decide) (by decide)
    (fun _ _ h => body_data h) rfl hda h₁₃
  generalize hX : (c₀ ++ bty ++ c₁ ++ bim ++ c₂ ++ bfn ++ c₃ ++ btb ++ c₄ ++ bme ++ c₅ ++ btg ++
    c₆ ++ bgl ++ c₇ ++ bex ++ c₈ ++ bst ++ c₉ ++ bel ++ c₁₀ ++ bdc ++ c₁₁ ++ bco ++ c₁₂ ++ bda ++
    c₁₃) = X at s13
  have hcX : c.rest = (magic ++ version) ++ X := by
    rw [hc, ← hX]; simp only [List.append_assoc]
  unfold readModule
  rw [StateT.run_bind, readHeader_readsBack hp (by simpa using hcX), ok_bind]
  have hp₁ := pos_advance hp hcX
  have hc₁ := rest_advance hcX
  simp only [StateT.run_bind, StateT.run_get]
  obtain ⟨fuel', -, e⟩ := s13 c.bytes.size _ [] hp₁ (by simpa using hc₁) (by
    have := remaining_eq hc₁
    simp only [List.append_nil] at this ⊢
    omega)
  dsimp only at e
  have hend : ({ c with pos := c.pos + (magic ++ version).length + X.length } : Cursor).rest = [] := by
    have := rest_advance (rest := []) (by simpa using hc₁)
    simpa [Nat.add_assoc] using this
  simp only [pure_bind, List.length_append] at e hend ⊢
  rw [e, go_end hend, ok_bind, remaining_run, ok_bind]
  have h0 := remaining_eq hend
  simp only [List.length_nil] at h0
  have hdc₁ : Option.all (fun x => x == data.length) ns.head? = true := by
    cases hh : ns.head? with
    | none => rfl
    | some n => simpa using hcount n (by simp [hh])
  have hdc₂ : (ns.head?.isSome || (codesDataIdxs codes).isEmpty) = true := by
    rcases hdataidx with h | h
    · simp [h]
    · simp [h]
  simp only [h0, beq_self_eq_true, ↓reduceIte, hfuncs, hdc₁, hdc₂]
  subst hX
  simp only [List.length_append, Nat.add_assoc]
  rfl

theorem decodeModule_complete {F : Forms} {b : ByteArray} {m : Wasm.Module}
    (h : Module F b.data.toList m) (hmax : ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals) :
    decodeModule b = .ok m := by
  unfold decodeModule
  rw [StateT.run'_eq, readModule_complete h hmax (c := ⟨b, 0⟩) (Nat.zero_le _) (by simp [Cursor.rest])]
  rfl

theorem decode?_complete {F : Forms} {b : ByteArray} {m : Wasm.Module}
    (h : Module F b.data.toList m) (hmax : ∀ f ∈ m.funcs, f.locals.length ≤ maxLocals) :
    decode? b = some m := by
  unfold decode?
  rw [decodeModule_complete h hmax]

end Silmaril.Proofs.Wasm.Binary.Core.Readback

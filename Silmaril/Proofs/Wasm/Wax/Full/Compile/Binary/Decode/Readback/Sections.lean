module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Module

public section

/-! # Readback of the section entries that carry expressions

Tables (with or without an initializer), globals, element segments, data segments and
function bodies, as the module writer `Binary.output` writes them, are read back by the
decoder's entry readers. Expressions are read without a hint table, so the laws are
`ReadsN` laws; every expression is assumed in the proved instruction fragment
(`Fits.instrs`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Vectors without a hint table -/

theorem rbN_forM_go {α β : Type} (f : α → Enc Unit) (r : Dec β) (norm : α → β) :
    ∀ l : List α, (∀ x ∈ l, ∃ bs, Emits (f x) bs ∧ ReadsN r bs (norm x)) →
      ∃ bs, Emits (l.forM f) bs ∧
        ∀ acc, ReadsN (vec.go r l.length acc) bs (acc.reverse ++ l.map norm) := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨[], by simpa [List.forM] using emits_pure,
      fun acc => by simpa [vec.go] using readsN_pure acc.reverse⟩
  | cons x l ih =>
    intro h
    obtain ⟨b₁, e₁, r₁⟩ := h x List.mem_cons_self
    obtain ⟨b₂, e₂, r₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨b₁ ++ b₂, ?_, fun acc => ?_⟩
    · have := emits_bind (f := fun _ => l.forM f) e₁ e₂
      simpa [List.forM] using this
    · simp only [List.length_cons, vec.go]
      have := readsN_bind (f := fun y => vec.go r l.length (y :: acc)) r₁ (r₂ (norm x :: acc))
      simpa using this

/-- `rb_vec` for elements read without a hint table. -/
theorem rbN_vec {α β : Type} (f : α → Enc Unit) (r : Dec β) (norm : α → β) (l : List α)
    (w : String) (hl : l.length < 2 ^ 32)
    (h : ∀ x ∈ l, ∃ bs, Emits (f x) bs ∧ ReadsN r bs (norm x)) :
    ∃ bs, Emits (Binary.vec f l) bs ∧ ReadsN (vec r w) bs (l.map norm) := by
  obtain ⟨bs, e, rd⟩ := rbN_forM_go f r norm l h
  refine ⟨uleb l.length ++ bs, ?_, ?_⟩
  · exact emits_bind (f := fun _ => l.forM f) (emits_u32 _ hl) e
  · unfold vec
    have := readsN_bind (f := fun n => vec.go r n [])
      (readsN_of_reads (reads_u32 s!"{w} count" hl)) (rd [])
    simpa using this

theorem readsN_readByte_bind {α : Type} (w : String) (b : UInt8) {f : Nat → Dec α}
    {bs : List UInt8} {a : α} (h : ReadsN (f b.toNat) bs a) :
    ReadsN (readByte w >>= f) (b :: bs) a :=
  readsN_bind (b₁ := [b]) (readsN_of_reads (reads_readByte w b)) h

/-! ## Tables -/

/-- Bounds of a table: its type fits, and its initializer is in the fragment. -/
@[expose] def Fits.table (t : Table) : Prop :=
  Fits.tableType t.type ∧ ∀ e, t.init = some e → Fits.instrs e

/-- A table entry, as the table section of `Binary.output` writes it. -/
theorem rb_table (t : Table) (hf : Fits.table t) :
    ∃ bs, Emits (match t.init with
      | some e => do Binary.byte 0x40; Binary.byte 0x00; Binary.tableType t.type; Binary.expr e
      | none => Binary.tableType t.type) bs ∧ ReadsN table bs t := by
  obtain ⟨ty, init⟩ := t
  cases init with
  | none =>
    obtain ⟨bs, e, r⟩ := rb_table_noInit ty hf.1
    exact ⟨bs, e, readsN_of_reads r⟩
  | some ex =>
    obtain ⟨bt, et, rt⟩ := rb_tableType ty hf.1
    obtain ⟨be, ee, re⟩ := rb_expr ex (hf.2 ex rfl)
    refine ⟨[(0x40 : Nat).toUInt8] ++ ([(0 : Nat).toUInt8] ++ (bt ++ be)), ?_, ?_⟩
    · exact emits_seq (emits_byte _) (emits_seq (emits_byte _) (emits_seq et ee))
    · unfold table
      refine readsN_peek_bind ?_
      simp only [show ((0x40 : Nat).toUInt8).toNat = 0x40 from rfl, beq_self_eq_true,
        ↓reduceIte, List.singleton_append]
      refine readsN_readByte_bind _ _ (readsN_pos_bind fun p => readsN_readByte_bind _ _ ?_)
      simp only [show ((0 : Nat).toUInt8).toNat = 0 from rfl, ne_eq, not_true_eq_false,
        ↓reduceIte]
      exact readsN_bind (readsN_of_reads rt) (readsN_bind_nil re (readsN_pure _))

/-! ## Globals -/

/-- A global entry, as the global section of `Binary.output` writes it. -/
theorem rb_global (g : Global) (ht : Fits.globalType g.type) (he : Fits.instrs g.init) :
    ∃ bs, Emits (do Binary.globalType g.type; Binary.expr g.init) bs ∧ ReadsN global bs g := by
  obtain ⟨bt, et, rt⟩ := rb_globalType g.type ht
  obtain ⟨be, ee, re⟩ := rb_expr g.init he
  refine ⟨bt ++ be, emits_seq et ee, ?_⟩
  unfold global
  exact readsN_bind (readsN_of_reads rt) (readsN_bind_nil re (readsN_pure _))

/-! ## Element segments -/

theorem reads_u32_byte (w : String) {k : Nat} (h : k < 128) : Reads (u32 w) [k.toUInt8] k := by
  have := reads_u32 w (n := k) (by omega)
  rwa [uleb_small h] at this

theorem funcIndices?_map (is : List Nat) :
    Binary.funcIndices? (is.map fun f => [(.refFunc f : BInstr)]) = some is := by
  induction is with
  | nil => rfl
  | cons f is ih => simp [Binary.funcIndices?, ih]

theorem funcIndices?_eq : ∀ {l : List (List BInstr)} {is : List Nat},
    Binary.funcIndices? l = some is → l = is.map fun f => [(.refFunc f : BInstr)]
  | [], is, h => by simp [Binary.funcIndices?] at h; subst h; rfl
  | [] :: _, _, h | (_ :: _ :: _) :: _, _, h => by simp [Binary.funcIndices?] at h
  | [i] :: l, is, h => by
    cases i <;> simp [Binary.funcIndices?] at h
    obtain ⟨is', h', rfl⟩ := h
    simp [funcIndices?_eq h']

/-- Bounds of an element segment: its type fits, it has fewer than `2 ^ 32` items, every
item and offset is in the fragment, and a table index fits a `u32`. -/
@[expose] def Fits.elem (e : Elem) : Prop :=
  Fits.refType e.type ∧ e.init.length < 2 ^ 32 ∧ (∀ x ∈ e.init, Fits.instrs x) ∧
    ∀ t off, e.mode = .active t off → t < 2 ^ 32 ∧ Fits.instrs off

theorem reads_elemKind : Reads elemKind [(0 : Nat).toUInt8] () := by
  unfold elemKind
  refine reads_pos_bind fun p => reads_readByte_bind _ _ ?_
  simp only [show ((0 : Nat).toUInt8).toNat = 0 from rfl, ne_eq, not_true_eq_false, ↓reduceIte]
  exact reads_pure _

theorem readsN_elem_of {flags : Nat} {bs : List UInt8} {e : Elem} (hk : flags < 128)
    (hb : ∀ p, ReadsN (elemBody p flags) bs e) (hw : writerElemFlags e = flags) :
    ReadsN elem ((flags.toUInt8) :: bs) (e, []) := by
  unfold elem
  refine readsN_pos_bind fun p => readsN_bind (b₁ := [flags.toUInt8])
    (readsN_of_reads (reads_u32_byte _ hk)) (readsN_bind_nil (hb p) ?_)
  simp only [hw, ↓reduceIte]
  exact readsN_pure _

theorem rb_elem (e : Elem) (hf : Fits.elem e) :
    ∃ bs, Emits (Binary.elemSegment e) bs ∧ ReadsN elem bs (e, []) := by
  obtain ⟨ty, init, mode⟩ := e
  obtain ⟨hty, hl, hi, hm⟩ := hf
  obtain ⟨bx, ex, rx⟩ := rbN_vec Binary.expr expr id init "element" hl fun x hx => rb_expr x (hi x hx)
  simp only [List.map_id_fun, id_eq] at rx
  obtain ⟨br, er, rr⟩ := rb_refType ty hty
  by_cases hA : ∃ is, ty = ⟨false, .func⟩ ∧ Binary.funcIndices? init = some is
  · obtain ⟨is, rfl, hfi⟩ := hA
    have hinit := funcIndices?_eq hfi
    subst hinit
    have his : ∀ f ∈ is, f < 2 ^ 32 := fun f hf' => by
      have := hi [.refFunc f] (List.mem_map_of_mem (f := fun f => [(.refFunc f : BInstr)]) hf')
      simpa [Fits.instrs, Fits.instr] using this
    obtain ⟨bf, ef, rf⟩ := rb_vec (fun f => Binary.u32 f "function index") (u32 "function index")
      id is "element" (by simpa using hl) fun f hf' => ⟨_, emits_u32 _ (his f hf'), reads_u32 _ (his f hf')⟩
    simp only [List.map_id_fun, id_eq] at rf
    have rfs : ReadsN (vec (u32 "function index") "element" >>= fun l =>
        (pure (l.map fun f => [(.refFunc f : BInstr)]) : Dec (List (List BInstr)))) bf (is.map fun f => [(.refFunc f : BInstr)]) :=
      readsN_bind_nil (readsN_of_reads rf) (readsN_pure _)
    have hw : ∀ m, writerElemFlags ⟨⟨false, .func⟩, is.map fun f => [(.refFunc f : BInstr)], m⟩ =
        match m with | .active 0 _ => 0 | .active _ _ => 2 | .passive => 1 | .declare => 3 := by
      intro m; rcases m with _ | ⟨_ | _, _⟩ | _ <;> simp [writerElemFlags, hfi]
    cases mode with
    | passive =>
      refine ⟨[(1:Nat).toUInt8, (0:Nat).toUInt8] ++ bf, ?_, ?_⟩
      · have := emits_seq (emits_byte 0x01) (emits_seq (emits_byte 0x00) ef)
        simpa [Binary.elemSegment, hfi] using this
      · refine readsN_elem_of (flags := 1) (by omega) (fun p => ?_) (hw _)
        unfold elemBody
        exact readsN_bind (b₁ := [(0:Nat).toUInt8]) (readsN_of_reads reads_elemKind)
          (readsN_bind_nil rfs (readsN_pure _))
    | declare =>
      refine ⟨[(3:Nat).toUInt8, (0:Nat).toUInt8] ++ bf, ?_, ?_⟩
      · have := emits_seq (emits_byte 0x03) (emits_seq (emits_byte 0x00) ef)
        simpa [Binary.elemSegment, hfi] using this
      · refine readsN_elem_of (flags := 3) (by omega) (fun p => ?_) (hw _)
        unfold elemBody
        exact readsN_bind (b₁ := [(0:Nat).toUInt8]) (readsN_of_reads reads_elemKind)
          (readsN_bind_nil rfs (readsN_pure _))
    | active t off =>
      obtain ⟨ht, hoff⟩ := hm t off rfl
      obtain ⟨bo, eo, ro⟩ := rb_expr off hoff
      rcases t with _ | t
      · refine ⟨[(0:Nat).toUInt8] ++ (bo ++ bf), ?_, ?_⟩
        · have := emits_seq (emits_byte 0x00) (emits_seq eo ef)
          simpa [Binary.elemSegment, hfi] using this
        · refine readsN_elem_of (flags := 0) (by omega) (fun p => ?_) (hw _)
          unfold elemBody
          exact readsN_bind (b₁ := bo) (b₂ := bf) ro (readsN_bind_nil rfs (readsN_pure _))
      · refine ⟨[(2:Nat).toUInt8] ++ (uleb (t + 1) ++ (bo ++ ([(0:Nat).toUInt8] ++ bf))), ?_, ?_⟩
        · have := emits_seq (emits_byte 0x02) (emits_seq (emits_u32 "table index" ht)
            (emits_seq eo (emits_seq (emits_byte 0x00) ef)))
          simpa [Binary.elemSegment, hfi] using this
        · refine readsN_elem_of (flags := 2) (by omega) (fun p => ?_) (hw _)
          unfold elemBody
          exact readsN_bind (b₁ := uleb (t + 1)) (readsN_of_reads (reads_u32 _ ht))
            (readsN_bind (b₁ := bo) ro (readsN_bind (b₁ := [(0:Nat).toUInt8]) (b₂ := bf)
              (readsN_of_reads reads_elemKind) (readsN_bind_nil rfs (readsN_pure _))))
  · have hidx : (if ty.nullable = false ∧ ty.typ = HeapType.func then Binary.funcIndices? init
        else none) = none := by
      split
      · rename_i h
        cases hh : Binary.funcIndices? init with
        | none => rfl
        | some is =>
          obtain ⟨n, t⟩ := ty
          exact absurd ⟨is, by simp_all, hh⟩ hA
      · rfl
    cases mode with
    | passive =>
      refine ⟨[(5:Nat).toUInt8] ++ (br ++ bx), ?_, ?_⟩
      · have := emits_seq (emits_byte 0x05) (emits_seq er ex)
        simpa [Binary.elemSegment, hidx] using this
      · refine readsN_elem_of (flags := 5) (by omega) (fun p => ?_) (by simp [writerElemFlags, hidx])
        unfold elemBody
        exact readsN_bind (b₁ := br) (b₂ := bx) (readsN_of_reads rr) (readsN_bind_nil rx (readsN_pure _))
    | declare =>
      refine ⟨[(7:Nat).toUInt8] ++ (br ++ bx), ?_, ?_⟩
      · have := emits_seq (emits_byte 0x07) (emits_seq er ex)
        simpa [Binary.elemSegment, hidx] using this
      · refine readsN_elem_of (flags := 7) (by omega) (fun p => ?_) (by simp [writerElemFlags, hidx])
        unfold elemBody
        exact readsN_bind (b₁ := br) (b₂ := bx) (readsN_of_reads rr) (readsN_bind_nil rx (readsN_pure _))
    | active t off =>
      obtain ⟨ht, hoff⟩ := hm t off rfl
      obtain ⟨bo, eo, ro⟩ := rb_expr off hoff
      have r6 : ∀ p, ReadsN (elemBody p 6) (uleb t ++ (bo ++ (br ++ bx))) ⟨ty, init, .active t off⟩ :=
        fun p => by
          unfold elemBody
          exact readsN_bind (b₁ := uleb t) (readsN_of_reads (reads_u32 _ ht))
            (readsN_bind (b₁ := bo) ro (readsN_bind (b₁ := br) (b₂ := bx) (readsN_of_reads rr)
              (readsN_bind_nil rx (readsN_pure _))))
      have e6 := emits_seq (emits_byte 0x06) (emits_seq (emits_u32 "table index" ht)
        (emits_seq eo (emits_seq er ex)))
      rcases t with _ | t
      · by_cases hfr : ty.nullable = true ∧ ty.typ = HeapType.func
        · obtain ⟨n, h⟩ := ty
          obtain ⟨rfl, rfl⟩ := hfr
          refine ⟨[(4:Nat).toUInt8] ++ (bo ++ bx), ?_, ?_⟩
          · have := emits_seq (emits_byte 0x04) (emits_seq eo ex)
            simpa [Binary.elemSegment, hidx] using this
          · refine readsN_elem_of (flags := 4) (by omega) (fun p => ?_)
              (by simp [writerElemFlags])
            unfold elemBody
            exact readsN_bind (b₁ := bo) (b₂ := bx) ro (readsN_bind_nil rx (readsN_pure _))
        · refine ⟨_, by simpa [Binary.elemSegment, hidx, hfr] using e6, ?_⟩
          exact readsN_elem_of (flags := 6) (by omega) r6 (by simp [writerElemFlags, hidx, hfr])
      · refine ⟨_, by simpa [Binary.elemSegment, hidx] using e6, ?_⟩
        exact readsN_elem_of (flags := 6) (by omega) r6 (by simp [writerElemFlags, hidx])

/-! ## Data segments -/

/-- Bounds of a data segment: its bytes fit a `u32` length, it is not declarative (the
writer rejects that), and an active segment's memory index fits a `u32` and its offset is
in the fragment. -/
@[expose] def Fits.data (d : Data) : Prop :=
  d.init.size < 2 ^ 32 ∧ d.mode ≠ .declare ∧
    ∀ m off, d.mode = .active m off → m < 2 ^ 32 ∧ Fits.instrs off

theorem rb_dataPayload (b : ByteArray) (h : b.size < 2 ^ 32) :
    Emits (do Binary.u32 b.size "data size"; Binary.bytes b.toList) (uleb b.size ++ b.data.toList) ∧
      Reads (do let n ← u32 "data size"; readBytes n "data") (uleb b.size ++ b.data.toList) b := by
  refine ⟨?_, ?_⟩
  · have := emits_seq (emits_u32 "data size" h) (emits_bytes b.data.toList)
    simpa [byteArray_toList] using this
  · refine reads_bind (reads_u32 _ h) ?_
    have := reads_readBytes "data" b.data.toList
    simpa using this

theorem rb_data (d : Data) (hf : Fits.data d) :
    ∃ bs, Emits (Binary.dataSegment d) bs ∧ ReadsN data bs (d, []) := by
  obtain ⟨init, mode⟩ := d
  obtain ⟨hs, hd, hm⟩ := hf
  obtain ⟨ep, rp⟩ := rb_dataPayload init hs
  have rp' : ∀ (m : SegmentMode) (nm : List Normalized),
      ReadsN (do let n ← u32 "data size"
                 return (({ init := ← readBytes n "data", mode := m } : Data), nm))
        (uleb init.size ++ init.data.toList) (⟨init, m⟩, nm) := fun m nm =>
    readsN_bind (readsN_of_reads (reads_u32 _ hs))
      (readsN_bind_nil (readsN_of_reads (by simpa using reads_readBytes "data" init.data.toList))
        (readsN_pure _))
  cases mode with
  | declare => exact absurd rfl hd
  | passive =>
    refine ⟨[(1:Nat).toUInt8] ++ (uleb init.size ++ init.data.toList), ?_, ?_⟩
    · simpa [Binary.dataSegment] using emits_seq (emits_byte 0x01) ep
    · unfold data
      refine readsN_pos_bind fun p => readsN_bind (b₁ := [(1:Nat).toUInt8])
        (readsN_of_reads (reads_u32_byte _ (by omega))) ?_
      dsimp only
      exact readsN_bind (b₁ := []) (readsN_pure _) (rp' _ _)
  | active mem off =>
    obtain ⟨hmem, hoff⟩ := hm mem off rfl
    obtain ⟨bo, eo, ro⟩ := rb_expr off hoff
    rcases mem with _ | mem
    · refine ⟨[(0:Nat).toUInt8] ++ (bo ++ (uleb init.size ++ init.data.toList)), ?_, ?_⟩
      · simpa [Binary.dataSegment] using emits_seq (emits_byte 0x00) (emits_seq eo ep)
      · unfold data
        refine readsN_pos_bind fun p => readsN_bind (b₁ := [(0:Nat).toUInt8])
          (readsN_of_reads (reads_u32_byte _ (by omega))) ?_
        exact readsN_bind (b₁ := bo) ro (readsN_bind (b₁ := []) (readsN_pure _) (rp' _ _))
    · refine ⟨[(2:Nat).toUInt8] ++ (uleb (mem + 1) ++ (bo ++ (uleb init.size ++ init.data.toList))),
        ?_, ?_⟩
      · simpa [Binary.dataSegment] using
          emits_seq (emits_byte 0x02) (emits_seq (emits_u32 "memory index" hmem) (emits_seq eo ep))
      · unfold data
        refine readsN_pos_bind fun p => readsN_bind (b₁ := [(2:Nat).toUInt8])
          (readsN_of_reads (reads_u32_byte _ (by omega))) ?_
        exact readsN_bind (b₁ := uleb (mem + 1)) (readsN_of_reads (reads_u32 _ hmem))
          (readsN_bind (b₁ := bo) ro (readsN_bind (b₁ := []) (readsN_pure _) (rp' _ _)))

/-! ## Function bodies -/

/-- `exprOf` with no hint table, at any origin, on the writer's bytes of an expression of the
fragment. -/
theorem exprOf_of_rb {e : List BInstr} {bs : List UInt8} (rb : ReadsN expr bs e) (origin : Nat) :
    exprOf ⟨bs.toArray⟩ #[] origin = .ok e := by
  have := rb { bytes := ⟨bs.toArray⟩, origin } [] rfl (by simp) (by simp [Cursor.rest])
  simp only [StateT.run] at this
  simp [exprOf, run, checkHints, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, this, get, getThe, MonadStateOf.get, StateT.get, forIn, ForIn.forIn]
  simp [ByteArray.size]

/-- A function body as the writer's `codeBody` writes it (its bytes `o.bytes`) is read back
by `decodeBodies`: the locals vector gives `c.locals`, in maximal runs, and takes `u` bytes;
the rest, decoded by `exprOf` without a hint table (from any origin), gives `c.body`. -/
theorem rb_codeBody (c : Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) (hb : Fits.instrs c.body) :
    ∃ (o : Out) (u : Nat), (∀ s, (Binary.codeBody c).run s = .ok (o, s)) ∧
      (∀ off, decodeBodies.runLocals off ⟨o.bytes⟩ = .ok ((c.locals, true), u)) ∧
      ∀ origin, exprOf ((⟨o.bytes⟩ : ByteArray).extract u o.bytes.size) #[] origin = .ok c.body := by
  obtain ⟨bl, el, rl⟩ := rb_locals c.locals hn hl
  obtain ⟨be, ee, re⟩ := rb_expr c.body hb
  have e := (emits_seq el ee) {}
  refine ⟨{ bytes := (bl ++ be).toArray }, bl.length, fun s => ?_, fun off => ?_, fun origin => ?_⟩
  · simp only [Binary.codeBody, Binary.sub, Binary.run]
    simp only [StateT.run] at e ⊢
    rw [e]
    simp [Except.map, pure, StateT.pure, Except.pure]
  · have := rl { bytes := ⟨(bl ++ be).toArray⟩ } be (by simp) (by simp [Cursor.rest])
    simp only [StateT.run] at this
    simp [decodeBodies.runLocals, StateT.run, this]
  · have hx : (⟨(bl ++ be).toArray⟩ : ByteArray).extract bl.length (bl ++ be).toArray.size =
        ⟨be.toArray⟩ := by
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      apply Array.ext'
      simp [List.extract_eq_take_drop]
    rw [hx]
    exact exprOf_of_rb re origin

/-- The code section's entry framing: the writer's `u32 size; bytes` is read by the
decoder's entry reader as the body's module offset (`base` plus the cursor position after
the size) and its bytes. -/
theorem rb_codeEntry (body : List UInt8) (h : body.length < 2 ^ 32) (base : Nat) :
    Emits (do Binary.u32 body.toArray.size "body size"; Binary.bytes body.toArray.toList)
        (uleb body.length ++ body) ∧
      ∀ (c : Cursor) (rest : List UInt8), c.pos ≤ c.bytes.size →
        c.rest = uleb body.length ++ body ++ rest →
        (do let n ← u32 "body size"
            let o := base + (← pos)
            return (o, ← readBytes n "function body") : Dec (Nat × ByteArray)).run c =
          .ok ((base + (c.pos + (uleb body.length).length), ⟨body.toArray⟩),
            { c with pos := c.pos + (uleb body.length ++ body).length }) := by
  refine ⟨by simpa using emits_seq (emits_u32 "body size" h) (emits_bytes body), ?_⟩
  intro c rest hp hc
  have e₁ := reads_u32 "body size" h c (body ++ rest) hp (by rw [hc, List.append_assoc])
  have hc₂ : ({ c with pos := c.pos + (uleb body.length).length } : Cursor).rest = body ++ rest := by
    simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.append_assoc, List.drop_left]
  have hp₂ : c.pos + (uleb body.length).length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega
  have e₂ := reads_readBytes "function body" body _ rest hp₂ hc₂
  simp only [StateT.run] at e₁ e₂
  simp [StateT.run, bind, StateT.bind, Except.bind, e₁, e₂, pos, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, Nat.add_assoc]

/-! ## Section payloads -/

theorem rb_tableSection (ts : List Table) (hl : ts.length < 2 ^ 32) (h : ∀ t ∈ ts, Fits.table t) :
    ∃ bs, Emits (Binary.vec (fun t => match t.init with
      | some e => do Binary.byte 0x40; Binary.byte 0x00; Binary.tableType t.type; Binary.expr e
      | none => Binary.tableType t.type) ts) bs ∧ ReadsN (vec table "table") bs ts := by
  simpa using rbN_vec _ table id ts "table" hl fun t ht => rb_table t (h t ht)

theorem rb_globalSection (gs : List Global) (hl : gs.length < 2 ^ 32)
    (h : ∀ g ∈ gs, Fits.globalType g.type ∧ Fits.instrs g.init) :
    ∃ bs, Emits (Binary.vec (fun g => do Binary.globalType g.type; Binary.expr g.init) gs) bs ∧
      ReadsN (vec global "global") bs gs := by
  simpa using rbN_vec _ global id gs "global" hl fun g hg => rb_global g (h g hg).1 (h g hg).2

theorem rb_elemSection (es : List Elem) (hl : es.length < 2 ^ 32) (h : ∀ e ∈ es, Fits.elem e) :
    ∃ bs, Emits (Binary.vec Binary.elemSegment es) bs ∧
      ReadsN (vec elem "element segment") bs (es.map (·, [])) :=
  rbN_vec _ elem _ es _ hl fun e he => rb_elem e (h e he)

theorem rb_dataSection (ds : List Data) (hl : ds.length < 2 ^ 32) (h : ∀ d ∈ ds, Fits.data d) :
    ∃ bs, Emits (Binary.vec Binary.dataSegment ds) bs ∧
      ReadsN (vec data "data segment") bs (ds.map (·, [])) :=
  rbN_vec _ data _ ds _ hl fun d hd => rb_data d (h d hd)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Sections
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Join

@[expose] public section

/-! # Module readback: `decodeModule` after `outputBytes`

The first module-level readback law of the Wax target binary format: the bytes the module
writer `Binary.outputBytes` produces for an output with no metadata and no import groups
are decoded by `Decode.decodeModule` back to the payload (type names erased), with empty
metadata, the decoder's normal encoding, and no flags (`decodeModule_outputBytes`).

The proof has three layers.

1. **Writer.** Under the hypotheses, `Binary.output` is the header followed by the frames of
   an explicit section list `writerSections` (`output_eq`). `splitModule_write` then gives the
   section contents back from `splitModule`.
2. **Section walk.** `Inv` describes the decoder's accumulator after a prefix of the known
   sections; `Runs L P Q` says that `Acc.known`, folded over sections with ids and payloads
   `L`, takes `P` to `Q`. There is one step lemma per section id (`step_*`) and one `Runs`
   lemma per optional section (`runs_*`); `Runs.append` chains them in the writer's order.
3. **Bodies and checks.** `decode_of_loop` runs the count checks, the (empty) hint table and
   `decodeBodies` (`decodeBodies_ok`) after the walk.
-/


namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

mutual
theorem hintFree_instr (i : BInstr) (h : Fits.instr i) : HintFree.instr i = true := by
  cases i with
  | block l t b => simp only [Fits.instr] at h; simp only [HintFree.instr]; exact hintFree_list b h.2
  | loop l t b => simp only [Fits.instr] at h; simp only [HintFree.instr]; exact hintFree_list b h.2
  | «if» l t a e =>
    simp only [Fits.instr] at h; simp only [HintFree.instr, Bool.and_eq_true]
    exact ⟨hintFree_list a h.2.1, hintFree_list e h.2.2⟩
  | tryTable l t cs b =>
    simp only [Fits.instr] at h; simp only [HintFree.instr]; exact hintFree_list b h.2.2.2
  | «try» l t b cs ca =>
    simp only [Fits.instr] at h; simp only [HintFree.instr, Bool.and_eq_true]
    exact ⟨⟨hintFree_list b h.2.1, hintFree_handlers cs h.2.2.1⟩, hintFree_catchAll ca h.2.2.2⟩
  | hinted h' j => simp [Fits.instr] at h
  | _ => simp [HintFree.instr]
theorem hintFree_list (l : List BInstr) (h : Fits.instrs l) : HintFree.list l = true := by
  cases l with
  | nil => rfl
  | cons i is =>
    simp only [Fits.instrs] at h; simp only [HintFree.list, Bool.and_eq_true]
    exact ⟨hintFree_instr i h.1, hintFree_list is h.2⟩
theorem hintFree_handlers (cs : List (Nat × List BInstr)) (h : Fits.handlers cs) :
    HintFree.catches cs = true := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    obtain ⟨t, b⟩ := c
    simp only [Fits.handlers] at h; simp only [HintFree.catches, Bool.and_eq_true]
    exact ⟨hintFree_list b h.2.1, hintFree_handlers cs h.2.2⟩
theorem hintFree_catchAll (o : Option (List BInstr)) (h : Fits.catchAll o) : HintFree.opt o = true := by
  cases o with
  | none => rfl
  | some b => simp only [Fits.catchAll] at h; simp only [HintFree.opt]; exact hintFree_list b h
end

mutual
theorem preorder_instr (i : BInstr) (h : HintFree.instr i = true) :
    ∀ j ∈ i.preorder, ∀ h' j', j ≠ .hinted h' j' := by
  cases i with
  | block l t b =>
    simp only [HintFree.instr] at h; simp only [Instr.preorder, List.mem_cons]
    rintro j (rfl | hj) <;> [simp; exact preorder_list b h j hj]
  | loop l t b =>
    simp only [HintFree.instr] at h; simp only [Instr.preorder, List.mem_cons]
    rintro j (rfl | hj) <;> [simp; exact preorder_list b h j hj]
  | «if» l t a e =>
    simp only [HintFree.instr, Bool.and_eq_true] at h
    simp only [Instr.preorder, List.mem_cons, List.mem_append]
    rintro j (rfl | hj | hj) <;> [simp; exact preorder_list a h.1 j hj; exact preorder_list e h.2 j hj]
  | tryTable l t cs b =>
    simp only [HintFree.instr] at h; simp only [Instr.preorder, List.mem_cons]
    rintro j (rfl | hj) <;> [simp; exact preorder_list b h j hj]
  | «try» l t b cs ca =>
    simp only [HintFree.instr, Bool.and_eq_true] at h
    simp only [Instr.preorder, List.mem_cons, List.mem_append]
    rintro j (rfl | (hj | hj) | hj) <;>
      [simp; exact preorder_list b h.1.1 j hj; exact preorder_catches cs h.1.2 j hj;
       exact preorder_opt ca h.2 j hj]
  | hinted h' j => simp [HintFree.instr] at h
  | _ => simp [Instr.preorder]
theorem preorder_list (l : List BInstr) (h : HintFree.list l = true) :
    ∀ j ∈ preorderList l, ∀ h' j', j ≠ .hinted h' j' := by
  cases l with
  | nil => simp [preorderList]
  | cons i is =>
    simp only [HintFree.list, Bool.and_eq_true] at h
    simp only [preorderList, List.mem_append]
    rintro j (hj | hj) <;> [exact preorder_instr i h.1 j hj; exact preorder_list is h.2 j hj]
theorem preorder_catches (cs : List (Nat × List BInstr)) (h : HintFree.catches cs = true) :
    ∀ j ∈ preorderCatches (R := Spelling.binary) cs, ∀ h' j', j ≠ .hinted h' j' := by
  cases cs with
  | nil => simp [preorderCatches]
  | cons c cs =>
    obtain ⟨t, b⟩ := c
    simp only [HintFree.catches, Bool.and_eq_true] at h
    simp only [preorderCatches, List.mem_append]
    rintro j (hj | hj) <;> [exact preorder_list b h.1 j hj; exact preorder_catches cs h.2 j hj]
theorem preorder_opt (o : Option (List BInstr)) (h : HintFree.opt o = true) :
    ∀ j ∈ preorderOpt o, ∀ h' j', j ≠ .hinted h' j' := by
  cases o with
  | none => simp [preorderOpt]
  | some b => simp only [HintFree.opt] at h; simp only [preorderOpt]; exact preorder_list b h
end

theorem hasHints_false {b : List BInstr} (h : HintFree.list b = true) : Binary.hasHints b = false := by
  unfold Binary.hasHints
  rw [List.any_eq_false]
  intro j hj
  have := preorder_list b h j hj
  cases j <;> simp_all

mutual
theorem attach_nil_instr (i : BInstr) (n : Nat) : (attachInstr [] i n).1 = i := by
  cases i with
  | block l t b => simp only [attachInstr, hintAt, List.find?_nil, Option.map_none]; rw [attach_nil_list]
  | loop l t b => simp only [attachInstr, hintAt, List.find?_nil, Option.map_none]; rw [attach_nil_list]
  | «if» l t a e =>
    simp only [attachInstr, hintAt, List.find?_nil, Option.map_none]; rw [attach_nil_list, attach_nil_list]
  | tryTable l t cs b => simp only [attachInstr, hintAt, List.find?_nil, Option.map_none]; rw [attach_nil_list]
  | «try» l t b cs ca =>
    simp only [attachInstr, hintAt, List.find?_nil, Option.map_none]
    rw [attach_nil_list, attach_nil_catches, attach_nil_opt]
  | hinted h j => simp only [attachInstr]; rw [attach_nil_instr]
  | _ => simp [attachInstr, hintAt]
theorem attach_nil_list (l : List BInstr) (n : Nat) : (attachList [] l n).1 = l := by
  cases l with
  | nil => rfl
  | cons i is => simp only [attachList]; rw [attach_nil_instr, attach_nil_list]
theorem attach_nil_catches (cs : List (Nat × List BInstr)) (n : Nat) : (attachCatches [] cs n).1 = cs := by
  cases cs with
  | nil => rfl
  | cons c cs => obtain ⟨t, b⟩ := c; simp only [attachCatches]; rw [attach_nil_list, attach_nil_catches]
theorem attach_nil_opt (o : Option (List BInstr)) (n : Nat) : (attachOpt [] o n).1 = o := by
  cases o with
  | none => rfl
  | some b => simp only [attachOpt]; rw [attach_nil_list]
end

/-! ## Emits helpers -/

theorem emits_det {e : Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e b₁) (h₂ : Emits e b₂) :
    b₁ = b₂ := by
  have := (h₁ {}).symm.trans (h₂ {})
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and, Out.mk.injEq] at this
  simpa using this.1

theorem emits_forM {α : Type} (f : α → Enc Unit) :
    ∀ l : List α, (∀ x ∈ l, ∃ bs, Emits (f x) bs) → ∃ bs, Emits (l.forM f) bs
  | [], _ => ⟨[], by simpa [List.forM] using emits_pure⟩
  | x :: l, h => by
    obtain ⟨b₁, e₁⟩ := h x List.mem_cons_self
    obtain ⟨b₂, e₂⟩ := emits_forM f l fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨b₁ ++ b₂, by simpa [List.forM] using emits_bind (f := fun _ => l.forM f) e₁ e₂⟩

theorem vec_prefix {α : Type} {f : α → Enc Unit} {l : List α} {bs : List UInt8}
    (hl : l.length < 2 ^ 32) (he : ∀ x ∈ l, ∃ b, Emits (f x) b) (h : Emits (Binary.vec f l) bs) :
    ∃ X, bs = uleb l.length ++ X := by
  obtain ⟨X, eX⟩ := emits_forM f l he
  exact ⟨X, emits_det h (emits_bind (f := fun _ => l.forM f) (emits_u32 _ hl) eX)⟩

theorem run_of_emits {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) :
    Binary.run e = .ok { bytes := bs.toArray } := by
  have := h {}
  simp only [Binary.run, StateT.run] at this ⊢
  rw [this]; simp [Except.map]

theorem eq_pure_of_run {α : Type} {e : Enc α} {a : α} (h : ∀ s, e.run s = .ok (a, s)) : e = pure a := by
  funext s; exact h s


/-! ## Writer -/

/-- `[x]` unless `c`. -/
def opt {α : Type} (c : Bool) (x : α) : List α := if c then [] else [x]

/-- The bytes of a function body as the writer's `codeBody` writes them, with no hints. -/
def bodyOut (c : Code) : Out :=
  { bytes := match (Binary.codeBody c).run {} with | .ok (o, _) => o.bytes | .error _ => #[] }

/-- A table entry, as `Binary.output` writes it. -/
def tableEntry (t : Table) : Enc Unit :=
  match t.init with
  | some e => do Binary.byte 0x40; Binary.byte 0x00; Binary.tableType t.type; Binary.expr e
  | none => Binary.tableType t.type

/-- The sections `Binary.output` writes for a payload with no metadata and no import groups. -/
def writerSections (m : Module) : List (Nat × Enc Unit) :=
  opt m.types.isEmpty (1, Binary.vec Binary.recType m.types) ++
  opt m.imports.isEmpty (2, Binary.vec Binary.importEntry (m.imports.map .single)) ++
  opt m.functions.isEmpty (3, Binary.vec (Binary.sIdx · "type index") m.functions) ++
  opt m.tables.isEmpty (4, Binary.vec tableEntry m.tables) ++
  opt m.memories.isEmpty (5, Binary.vec Binary.limits m.memories) ++
  opt m.tags.isEmpty (13, Binary.vec (fun t => do Binary.byte 0x00; Binary.sIdx t "type index") m.tags) ++
  opt m.globals.isEmpty (6, Binary.vec (fun g => do Binary.globalType g.type; Binary.expr g.init) m.globals) ++
  opt m.exports.isEmpty (7, Binary.vec (fun e => do
      Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
      Binary.sIdx e.index "export index") m.exports) ++
  (m.start.map fun s => (8, Binary.sIdx s "function index")).toList ++
  opt m.elem.isEmpty (9, Binary.vec Binary.elemSegment m.elem) ++
  opt m.data.isEmpty (12, Binary.u32 m.data.length "data count") ++
  opt m.code.isEmpty (10, Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)) ++
  opt m.data.isEmpty (11, Binary.vec Binary.dataSegment m.data)

theorem forM_opt (c : Bool) (x : Nat × Enc Unit) :
    (opt c x).forM (fun p => Binary.sect p.1 p.2) = (if c = true then pure () else Binary.sect x.1 x.2 : Enc Unit) := by
  cases c <;> simp [opt]

theorem importEntries_nil : ∀ l : List Import, Binary.importEntries [] l = pure (l.map .single)
  | [] => by simp [Binary.importEntries]
  | i :: l => by rw [Binary.importEntries, importEntries_nil l]; simp

theorem ite_jp {c : Bool} {S : Enc Unit} {k : Unit → Enc Unit} :
    (if c = true then k () else (S >>= k)) = ((if c = true then pure () else S : Enc Unit) >>= k) := by
  cases c <;> simp

theorem nameSection_empty (l : Bool) : Binary.nameSection {} l = pure () := by
  funext s
  cases l <;>
  simp [Binary.nameSection, Binary.sub, Binary.run, Binary.nameSubsection,
    Binary.indirectNameSubsection, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, Except.map]

theorem codeMetadataSection_nil (n : String) : Binary.codeMetadataSection n [] = pure () := by
  simp [Binary.codeMetadataSection]

theorem bodyOut_hints (c : Code) : (bodyOut c).hints = #[] := rfl

theorem mapM_zipIdx_pure {α β : Type} {F : α × Nat → Enc β} {g : α → β} :
    ∀ {l : List α} {k : Nat}, (∀ x ∈ l.zipIdx k, F x = pure (g x.1)) →
      (l.zipIdx k).mapM F = pure (l.map g)
  | [], _, _ => by simp
  | a :: l, k, h => by
    rw [List.zipIdx_cons, List.mapM_cons, h (a, k) (by simp),
      mapM_zipIdx_pure (fun x hx => h x (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hx))]
    simp

theorem mem_of_mem_zipIdx {α : Type} {l : List α} {x : α} {k n : Nat} (h : (x, k) ∈ l.zipIdx n) :
    x ∈ l := by
  obtain ⟨h1, h2, e⟩ := List.mem_zipIdx h
  rw [e]; exact List.getElem_mem _

theorem filterMap_none {α β : Type} (l : List α) : l.filterMap (fun _ => (none : Option β)) = [] := by
  simp

theorem listForM_append {α : Type} (f : α → Enc Unit) :
    ∀ l₁ l₂ : List α, (l₁ ++ l₂).forM f = (do l₁.forM f; l₂.forM f)
  | [], l₂ => by simp [List.forM]
  | a :: l₁, l₂ => by simp [List.forM]

theorem listForM_nil {α : Type} (f : α → Enc Unit) : ([] : List α).forM f = pure () := rfl

theorem listForM_cons {α : Type} (f : α → Enc Unit) (a : α) (l : List α) :
    (a :: l).forM f = (do f a; l.forM f) := rfl

theorem ite_seq {c : Bool} {S T : Enc Unit} :
    (if c = true then T else (S >>= fun _ => T)) = ((if c = true then pure () else S : Enc Unit) >>= fun _ => T) := by
  cases c <;> simp

theorem output_eq (m : Module) (labels : Bool)
    (hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c)) :
    Binary.output { payload := m, metadata := {}, encoding := { importGroups := [], labelNames := labels } } =
      (do Binary.bytes header; (writerSections m).forM fun p => Binary.sect p.1 p.2) := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only at hcode
  cases start <;>
  · simp (config := { zeta := false }) only [Binary.output, ite_jp, importEntries_nil, pure_bind]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_zipIdx_pure (g := bodyOut)]
    · simp (config := { zeta := false }) only [pure_bind, List.zipIdx_map,
        List.filterMap_map, Function.comp_def, Prod.map, bodyOut_hints, nameSection_empty,
        List.find?_nil, Option.map_none, Option.getD_none, Array.toList_empty, ↓reduceIte, List.isEmpty_nil]
      simp only [Binary.hintPayloads, List.filterMap_nil, Option.map_none, filterMap_none,
        codeMetadataSection_nil, pure_bind, ite_seq, writerSections, listForM_append,
        forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
        bind_assoc, bind_pure_unit, header]
      rfl
    · rintro ⟨c, k⟩ hx
      obtain ⟨h1, h2, h3⟩ := hcode c (mem_of_mem_zipIdx hx)
      simp [h1, h2, h3]

theorem runPayload_of_readsN {α : Type} {d : Dec α} {bs : List UInt8} {v : α} (h : ReadsN d bs v)
    (id base : Nat) : runPayload d id base ⟨bs.toArray⟩ = .ok v := by
  have := h { bytes := ⟨bs.toArray⟩ } [] rfl (by simp) (by simp [Cursor.rest])
  simp only [StateT.run] at this
  simp [runPayload, StateT.run, this, ByteArray.size]

/-- A section payload that starts with a nonzero `u32` count. -/
def CountNZ (p : List UInt8) : Prop := ∃ n X, p = uleb n ++ X ∧ n ≠ 0 ∧ n < 2 ^ 32

theorem count_run {p : List UInt8} (h : CountNZ p) :
    ∃ n c, (u32 "count").run { bytes := ⟨p.toArray⟩ } = .ok (n, c) ∧ n ≠ 0 := by
  obtain ⟨n, X, rfl, hn, hl⟩ := h
  have := reads_u32 "count" hl { bytes := ⟨(uleb n ++ X).toArray⟩ } X (by simp) (by simp [Cursor.rest])
  exact ⟨n, _, this, hn⟩

structure Inv (M : Module) (G : List ImportGroup) (H : List (String × Nat × ByteArray))
    (dc : Option Nat) (B : List ByteArray) (bound : Nat) (a : Acc) : Prop where
  m : a.m = M
  groups : a.groups = G
  dataCount : a.dataCount = dc
  bodies : a.bodies.map (·.2) = B
  names : a.names = {}
  tf : a.targetFeatures = []
  hints : a.hintSections = H
  extras : a.extras = []
  outside : a.outside = []
  normalized : a.normalized = []
  rank : ∀ x, a.lastRank = some x → x < bound
  nameRead : a.nameRead = false
  tfRead : a.targetFeaturesRead = false

def idp (r : RawSection) : Nat × List UInt8 := (r.id, r.payload)

theorem forIn_known (g : RawSection × Nat → Acc → Except Error (ForInStep Acc)) :
    ∀ (secs : List RawSection) (k : Nat) (a : Acc), (∀ s ∈ secs, s.id ≠ 0) →
    forIn (secs.zipIdx k) a (fun x r => if x.1.id = 0 then g x r else do
        let y ← r.known x.1
        pure (ForInStep.yield y)) = secs.foldlM Acc.known a
  | [], _, _, _ => rfl
  | s :: secs, k, a, h => by
    rw [List.zipIdx_cons, List.forIn_cons, List.foldlM_cons]
    simp only [h s List.mem_cons_self, ↓reduceIte, bind_assoc, pure_bind]
    congr 1
    funext y
    exact forIn_known g secs (k + 1) y fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

theorem placementIssues_nil (secs : List (Nat × Option String × Nat)) (h : ∀ x ∈ secs, x.1 ≠ 0) :
    placementIssues secs = [] := by
  unfold placementIssues
  simp only [List.filterMap_eq_nil_iff]
  rintro ⟨⟨id, n, off⟩, k⟩ hm
  have := h _ (mem_of_mem_zipIdx hm)
  simp [this]

theorem decode_of_loop (bs : List UInt8) (secs : List RawSection) (hs : splitModule bs = .ok secs)
    (h0 : ∀ s ∈ secs, s.id ≠ 0) (a : Acc) (hloop : secs.foldlM Acc.known {} = .ok a)
    (M : Module) (dc : Option Nat) (B : List ByteArray) (hinv : Inv M [] [] dc B 13 a)
    (hfc : M.functions.length = B.length)
    (hdc : dc = if M.data.isEmpty then none else some M.data.length)
    (codes : List Code) (hbodies : decodeBodies a {} = .ok (codes, [], [])) :
    ∃ d, decodeModule ⟨bs.toArray⟩ = .ok d ∧ d.output.payload = { M with code := codes } ∧
      d.output.metadata = {} ∧ d.output.encoding = { importGroups := [], labelNames := true } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, -, -⟩ := hinv
  have hlen : a.bodies.length = B.length := by rw [← hb, List.length_map]
  unfold decodeModule
  simp only [hs, ok_bind]
  rw [forIn_known _ secs 0 {} h0, hloop]
  simp only [ok_bind, hm, hlen, hfc, hd, hdc]
  have hlay : placementIssues (secs.map fun s =>
      (s.id, if s.id = 0 then Option.map (fun x => x.1) (customName s).toOption else none, s.offset)) = [] :=
    placementIssues_nil _ (by simpa using h0)
  simp only [hh, List.find?_nil, hintSectionNames, List.forIn_cons, List.forIn_nil, pure_bind]
  by_cases hde : M.data.isEmpty = true
  · simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩
  · have hne : M.data.length ≠ 0 := by simpa using hde
    simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies, Bool.false_eq_true, hne]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩

theorem forIn_bodies {β γ : Type} (R : Nat × ByteArray → Code → Prop)
    (F : (Nat × ByteArray) × Nat → List Code × β × γ →
      Except Error (ForInStep (List Code × β × γ)))
    (hF : ∀ p c k st, R p c → F (p, k) st = .ok (.yield (st.1 ++ [c], st.2))) :
    ∀ (l : List (Nat × ByteArray)) (codes : List Code) (k : Nat) (st : List Code × β × γ),
      List.Forall₂ R l codes → forIn (l.zipIdx k) st F = .ok (st.1 ++ codes, st.2)
  | [], [], _, st, _ => by simp; rfl
  | p :: l, c :: codes, k, st, .cons hr h => by
    rw [List.zipIdx_cons, List.forIn_cons, hF p c k st hr]
    simp only [ok_bind]
    rw [forIn_bodies R F hF l codes (k + 1) _ h]
    simp

/-- What `decodeBodies` needs of one code entry: its locals and body read back, and the
body carries no hints. -/
def BodyOK (p : Nat × ByteArray) (c : Code) : Prop :=
  (∃ u, (∀ off, decodeBodies.runLocals off p.2 = .ok ((c.locals, true), u)) ∧
    ∀ origin, exprOf (p.2.extract u p.2.size) #[] origin = .ok c.body) ∧
  detachHints c.body = (c.body, [])

theorem decodeBodies_ok (a : Acc) (codes : List Code) (h : List.Forall₂ BodyOK a.bodies codes) :
    decodeBodies a {} = .ok (codes, [], []) := by
  unfold decodeBodies
  simp only [List.nil_append, List.map_nil, List.forIn_nil, pure_bind]
  rw [forIn_bodies BodyOK _ ?_ a.bodies codes 0 ([], [], []) h]
  · rfl
  · rintro ⟨off, body⟩ c k st ⟨⟨u, hl, he⟩, hd⟩
    simp only at hl he
    simp only [hl, ok_bind, ↓reduceIte, List.find?_nil, Option.map_none, Option.getD_none,
      he, hd, List.isEmpty_nil, Option.isNone_none, Bool.and_self]
    rfl

/-! ## The section walk -/

def Runs (L : List (Nat × List UInt8)) (P Q : Acc → Prop) : Prop :=
  ∀ r : List RawSection, r.map idp = L → ∀ a, P a → ∃ a', r.foldlM Acc.known a = .ok a' ∧ Q a'

theorem Runs.append {L₁ L₂ : List (Nat × List UInt8)} {P Q R : Acc → Prop}
    (h₁ : Runs L₁ P Q) (h₂ : Runs L₂ Q R) : Runs (L₁ ++ L₂) P R := by
  intro r hr a ha
  obtain ⟨r₁, r₂, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hr
  obtain ⟨a₁, f₁, q₁⟩ := h₁ r₁ e1 a ha
  obtain ⟨a₂, f₂, q₂⟩ := h₂ r₂ e2 a₁ q₁
  exact ⟨a₂, by rw [List.foldlM_append, f₁, ok_bind, f₂], q₂⟩

theorem Runs.nil {P Q : Acc → Prop} (h : ∀ a, P a → Q a) : Runs [] P Q := by
  intro r hr a ha
  rw [List.map_eq_nil_iff] at hr
  subst hr
  exact ⟨a, rfl, h a ha⟩

theorem Runs.single {i : Nat} {bs : List UInt8} {P Q : Acc → Prop}
    (h : ∀ a s, P a → s.id = i → s.payload = bs → ∃ a', Acc.known a s = .ok a' ∧ Q a') :
    Runs [(i, bs)] P Q := by
  intro r hr a ha
  rw [List.map_eq_singleton_iff] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  simp only [idp, Prod.mk.injEq] at hs
  obtain ⟨a', e, q⟩ := h a s ha hs.1 hs.2
  exact ⟨a', by simp [e], q⟩

theorem Runs.opt {c : Bool} {i : Nat} {bs : List UInt8} {P Q : Acc → Prop}
    (hskip : c = true → ∀ a, P a → Q a)
    (hstep : c = false → ∀ a s, P a → s.id = i → s.payload = bs → ∃ a', Acc.known a s = .ok a' ∧ Q a') :
    Runs (opt c (i, bs)) P Q := by
  cases c
  · exact Runs.single (hstep rfl)
  · exact Runs.nil (hskip rfl)

theorem any_ge_false {o : Option Nat} {b r : Nat} (h : ∀ x, o = some x → x < b) (hb : b ≤ r) :
    o.any (fun x => decide (x ≥ r)) = false := by
  cases o with
  | none => rfl
  | some x => have := h x rfl; simp; omega

theorem step_types {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 0 a) (hid : s.id = 1) (hne : CountNZ s.payload) {v : List BRecType}
    (hp : runPayload (vec recType "recursion group") 1 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with types := v } G H dc B 1 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 0)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_functions {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 2 a) (hid : s.id = 3) (hne : CountNZ s.payload) {v : List Nat}
    (hp : runPayload (vec (u32 "type index") "function") 3 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with functions := v } G H dc B 3 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 2)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_tables {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 3 a) (hid : s.id = 4) (hne : CountNZ s.payload) {v : List Table}
    (hp : runPayload (vec table "table") 4 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with tables := v } G H dc B 4 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 3)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_memories {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 4 a) (hid : s.id = 5) (hne : CountNZ s.payload) {v : List Limits}
    (hp : runPayload (vec (limits true) "memory") 5 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with memories := v } G H dc B 5 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 4)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_tags {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 5 a) (hid : s.id = 13) (hne : CountNZ s.payload) {v : List Nat}
    (hp : runPayload (vec tag "tag") 13 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with tags := v } G H dc B 6 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 5)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_globals {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 6 a) (hid : s.id = 6) (hne : CountNZ s.payload) {v : List Global}
    (hp : runPayload (vec global "global") 6 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with globals := v } G H dc B 7 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 6)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_exports {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 7 a) (hid : s.id = 7) (hne : CountNZ s.payload) {v : List Export}
    (hp : runPayload (vec «export» "export") 7 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with exports := v } G H dc B 8 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 7)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_start {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 8 a) (hid : s.id = 8) {v : Nat}
    (hp : runPayload (u32 "function index") 8 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with start := some v } G H dc B 9 a' := by
  have hany := any_ge_false ha.rank (Nat.le_refl 8)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hp, ok_bind]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_imports {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M [] H dc B 1 a) (hid : s.id = 2) (hne : CountNZ s.payload) {v : List Import}
    (hp : runPayload (vec importEntry "import") 2 s.payloadOffset ⟨s.payload.toArray⟩ =
      .ok (v.map fun i => (some ([i], ImportGroup.single), ([] : List Normalized), ([] : List Outside)))) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with imports := v } [] H dc B 2 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 1)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  refine ⟨?_, by simp, hd, hb, hn, htf, hh, hx, by simpa using ho, by simpa using hno, by simp, hnr, htr⟩
  simp only [hm, List.flatMap_map, Option.map_some, Option.getD_some]
  simp

theorem step_elem {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 9 a) (hid : s.id = 9) (hne : CountNZ s.payload) {v : List Elem}
    (hp : runPayload (vec elem "element segment") 9 s.payloadOffset ⟨s.payload.toArray⟩ =
      .ok (v.map (·, []))) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with elem := v } G H dc B 10 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 9)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm, Function.comp_def], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_dataCount {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H none B 10 a) (hid : s.id = 12) {v : Nat}
    (hp : runPayload (u32 "data count") 12 s.payloadOffset ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv M G H (some v) B 11 a' := by
  have hany := any_ge_false ha.rank (Nat.le_refl 10)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hp, ok_bind]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨hm, hg, rfl, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_code {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc [] 11 a) (hid : s.id = 10) (hne : CountNZ s.payload) {v : List (Nat × ByteArray)}
    (hp : runPayload (vec (do
      let n ← u32 "body size"
      let o := s.payloadOffset + (← pos)
      return (o, ← readBytes n "function body")) "function body") 10 s.payloadOffset
        ⟨s.payload.toArray⟩ = .ok v) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv M G H dc (v.map (·.2)) 12 a' ∧ a'.bodies = v := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 11)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_, rfl⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨hm, hg, hd, rfl, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

theorem step_data {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M G H dc B 12 a) (hid : s.id = 11) (hne : CountNZ s.payload) {v : List Data}
    (hp : runPayload (vec data "data segment") 11 s.payloadOffset ⟨s.payload.toArray⟩ =
      .ok (v.map (·, []))) :
    ∃ a', Acc.known a s = .ok a' ∧ Inv { M with data := v } G H dc B 13 a' ∧ a'.bodies = a.bodies := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 12)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_, rfl⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  exact ⟨by simp [hm, Function.comp_def], hg, hd, hb, hn, htf, hh, hx, ho, by simpa using hno, by simp, hnr, htr⟩

/-! ## The code section payload -/

theorem rest_advance {c : Cursor} {b₁ b₂ : List UInt8} (hc : c.rest = b₁ ++ b₂) :
    ({ c with pos := c.pos + b₁.length } : Cursor).rest = b₂ := by
  simp only [Cursor.rest] at hc ⊢
  rw [← List.drop_drop, hc, List.drop_left]

theorem pos_advance {c : Cursor} {b₁ b₂ : List UInt8} (hp : c.pos ≤ c.bytes.size)
    (hc : c.rest = b₁ ++ b₂) : c.pos + b₁.length ≤ c.bytes.size := by
  have := congrArg List.length hc
  simp [Cursor.rest] at this; simp at hp ⊢; omega

theorem run_bind_ok {α β : Type} {d : Dec α} {g : α → Dec β} {c c₁ : Cursor} {x : α}
    {r : Except Error (β × Cursor)} (h₁ : d.run c = .ok (x, c₁)) (h₂ : (g x).run c₁ = r) :
    (d >>= g).run c = r := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h₁ h₂ ⊢
  rw [h₁]; exact h₂

theorem code_go (base : Nat) : ∀ (bodies : List (List UInt8)), (∀ b ∈ bodies, b.length < 2 ^ 32) →
    ∀ (acc : List (Nat × ByteArray)) (c : Cursor) (rest : List UInt8), c.pos ≤ c.bytes.size →
    c.rest = bodies.flatMap (fun b => uleb b.length ++ b) ++ rest →
    ∃ L : List (Nat × ByteArray),
      (vec.go (do
        let n ← u32 "body size"
        let o := base + (← pos)
        return (o, ← readBytes n "function body")) bodies.length acc).run c =
        .ok (acc.reverse ++ L,
          { c with pos := c.pos + (bodies.flatMap (fun b => uleb b.length ++ b)).length }) ∧
      L.map (·.2) = bodies.map (fun b => ⟨b.toArray⟩)
  | [], _, acc, c, rest, _, _ => ⟨[], by simp [vec.go, StateT.run, pure, StateT.pure, Except.pure], rfl⟩
  | b :: bodies, h, acc, c, rest, hp, hc => by
    have hb := h b List.mem_cons_self
    obtain ⟨-, re⟩ := rb_codeEntry b hb base
    have hc' : c.rest = uleb b.length ++ b ++ (bodies.flatMap (fun b => uleb b.length ++ b) ++ rest) := by
      rw [hc]; simp
    have e₁ := re c _ hp hc'
    have hc₂ := rest_advance hc'
    have hp₂ := pos_advance hp hc'
    obtain ⟨L, e₂, hL⟩ := code_go base bodies (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
      ((base + (c.pos + (uleb b.length).length), ⟨b.toArray⟩) :: acc) _ rest hp₂ hc₂
    refine ⟨(base + (c.pos + (uleb b.length).length), ⟨b.toArray⟩) :: L, ?_, by simp [hL]⟩
    simp only [List.length_cons, vec.go]
    rw [run_bind_ok e₁ e₂]
    simp [Nat.add_assoc]

theorem code_payload (base : Nat) (bodies : List (List UInt8)) (hl : bodies.length < 2 ^ 32)
    (h : ∀ b ∈ bodies, b.length < 2 ^ 32) :
    ∃ L : List (Nat × ByteArray),
      runPayload (vec (do
        let n ← u32 "body size"
        let o := base + (← pos)
        return (o, ← readBytes n "function body")) "function body") 10 base
        ⟨(uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)).toArray⟩ = .ok L ∧
      L.map (·.2) = bodies.map (fun b => ⟨b.toArray⟩) := by
  let P := uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)
  have hc : ({ bytes := ⟨P.toArray⟩ } : Cursor).rest = uleb bodies.length ++ (bodies.flatMap (fun b => uleb b.length ++ b) ++ []) := by
    simp [Cursor.rest, P]
  have e₁ := reads_u32 s!"{"function body"} count" hl { bytes := ⟨P.toArray⟩ } _ (by simp) hc
  obtain ⟨L, e₂, hL⟩ := code_go base bodies h [] _ [] (pos_advance (by simp) hc) (rest_advance hc)
  refine ⟨L, ?_, hL⟩
  have e := run_bind_ok (g := fun n => vec.go _ n []) e₁ e₂
  simp only [runPayload]
  unfold vec
  rw [e]
  simp [ByteArray.size]

/-! ## Writer facts -/

theorem attachHints_nil (b : List BInstr) : attachHints [] b = .ok b := by
  unfold attachHints
  have := attach_nil_list b 0
  simp only [List.map_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte, List.eraseDups_nil,
    List.length_nil, beq_self_eq_true, Bool.not_true]
  rw [this]

theorem u32_ok {n : Nat} {w : String} {s : Out} {r : Unit × Out} (h : (Binary.u32 n w).run s = .ok r) :
    n < 2 ^ 32 := by
  by_contra hn
  simp only [Binary.u32, Binary.u32?, hn, ↓reduceIte] at h
  cases h

theorem bind_ok_left {α β : Type} {d : Enc α} {g : α → Enc β} {s : Out} {r : β × Out}
    (h : (d >>= g).run s = .ok r) : ∃ x s₁, d.run s = .ok (x, s₁) ∧ (g x).run s₁ = .ok r := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  cases hd : d s with
  | error e => rw [hd] at h; cases h
  | ok p => rw [hd] at h; exact ⟨p.1, p.2, by simp [StateT.run, hd], h⟩

theorem forM_ok_mem {α : Type} {f : α → Enc Unit} :
    ∀ {l : List α} {s : Out} {r : Unit × Out}, (l.forM f).run s = .ok r →
      ∀ x ∈ l, ∃ s' r', (f x).run s' = .ok r'
  | [], _, _, _, x, hx => by cases hx
  | y :: l, s, r, h, x, hx => by
    obtain ⟨u, s₁, h₁, h₂⟩ := bind_ok_left h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, _, h₁⟩
    · exact forM_ok_mem h₂ x hx

theorem mapM_ok_mem {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {qs : List β}, l.mapM f = .ok qs → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, x, hx => by cases hx
  | y :: l, qs, h, x, hx => by
    rw [List.mapM_cons] at h
    cases h₁ : f y with
    | error e => rw [h₁] at h; cases h
    | ok b =>
      rw [h₁] at h
      cases h₂ : l.mapM f with
      | error e => rw [h₂] at h; cases h
      | ok bs =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, h₁⟩
        · exact mapM_ok_mem h₂ x hx

theorem emits_vec_flat {α : Type} {f : α → Enc Unit} {g : α → List UInt8} {l : List α}
    (hl : l.length < 2 ^ 32) (h : ∀ x ∈ l, Emits (f x) (g x)) :
    Emits (Binary.vec f l) (uleb l.length ++ l.flatMap g) := by
  have hf : ∀ l : List α, (∀ x ∈ l, Emits (f x) (g x)) → Emits (l.forM f) (l.flatMap g) := by
    intro l
    induction l with
    | nil => intro _; simpa [List.forM] using emits_pure
    | cons x l ih =>
      intro h
      simpa [List.forM] using
        emits_bind (f := fun _ => l.forM f) (h x List.mem_cons_self)
          (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact emits_bind (f := fun _ => l.forM f) (emits_u32 _ hl) (hf l h)

/-- The writer's code body and its readback. -/
theorem code_facts (c : Code) (hn : c.locals.length ≤ maxLocals) (hl : ∀ v ∈ c.locals, Fits.valType v)
    (hb : Fits.instrs c.body) :
    Binary.codeBody c = pure (bodyOut c) ∧ ∀ x, BodyOK (x, ⟨(bodyOut c).bytes⟩) c := by
  obtain ⟨bl, el, -⟩ := rb_locals c.locals hn hl
  obtain ⟨be, ee, -⟩ := rb_expr c.body hb
  have hrun := run_of_emits (emits_seq el ee)
  have hcb : ∀ s, (Binary.codeBody c).run s = .ok ({ bytes := (bl ++ be).toArray }, s) := by
    intro s
    simp only [Binary.codeBody, Binary.sub]
    rw [hrun]
    simp [StateT.run, pure, StateT.pure, Except.pure]
  have hbo : bodyOut c = { bytes := (bl ++ be).toArray } := by
    simp only [bodyOut]; rw [hcb]
  obtain ⟨o, u, ho, hloc, hex⟩ := rb_codeBody c hn hl hb
  have : o = { bytes := (bl ++ be).toArray } := by
    have := (ho {}).symm.trans (hcb {})
    simp only [Except.ok.injEq, Prod.mk.injEq] at this
    exact this.1
  subst this
  have hf := hintFree_list c.body hb
  refine ⟨eq_pure_of_run fun s => by rw [hcb, hbo], fun x => ⟨⟨u, ?_, ?_⟩, ?_⟩⟩
  · intro off; rw [hbo]; exact hloc off
  · intro origin; rw [hbo]; exact hex origin
  · exact detach_attach (by simp [HintsSorted]) hf (attachHints_nil c.body)

theorem Inv.mono {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} {r r' : Nat} {a : Acc}
    (h : Inv M G H dc B r a) (hr : r ≤ r') : Inv M G H dc B r' a :=
  { h with rank := fun x hx => Nat.lt_of_lt_of_le (h.rank x hx) hr }

theorem runs_types {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (ts : List BRecType)
    (bs : List UInt8) (hM : M.types = []) (hne : ts.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec recType "recursion group") 1 base ⟨bs.toArray⟩ = .ok (ts.map Norm.recType)) :
    Runs (opt ts.isEmpty (1, bs)) (Inv M G H dc B 0)
      (Inv { M with types := ts.map Norm.recType } G H dc B 1) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : ts = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with types := ([] : List BRecType).map Norm.recType } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_types ha hid (hne hc) (hp _)

theorem runs_imports {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (is : List Import)
    (bs : List UInt8) (hM : M.imports = []) (hne : is.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bs.toArray⟩ = .ok (is.map fun i => (some ([i], ImportGroup.single), ([] : List Normalized), ([] : List Outside)))) :
    Runs (opt is.isEmpty (2, bs)) (Inv M [] H dc B 1)
      (Inv { M with imports := is } [] H dc B 2) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : is = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with imports := ([] : List Import) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_imports ha hid (hne hc) (hp _)

theorem runs_functions {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (fs : List Nat)
    (bs : List UInt8) (hM : M.functions = []) (hne : fs.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec (u32 "type index") "function") 3 base ⟨bs.toArray⟩ = .ok (fs)) :
    Runs (opt fs.isEmpty (3, bs)) (Inv M G H dc B 2)
      (Inv { M with functions := fs } G H dc B 3) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : fs = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with functions := ([] : List Nat) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_functions ha hid (hne hc) (hp _)

theorem runs_tables {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (ts : List Table)
    (bs : List UInt8) (hM : M.tables = []) (hne : ts.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec table "table") 4 base ⟨bs.toArray⟩ = .ok (ts)) :
    Runs (opt ts.isEmpty (4, bs)) (Inv M G H dc B 3)
      (Inv { M with tables := ts } G H dc B 4) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : ts = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with tables := ([] : List Table) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_tables ha hid (hne hc) (hp _)

theorem runs_memories {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (ms : List Limits)
    (bs : List UInt8) (hM : M.memories = []) (hne : ms.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec (limits true) "memory") 5 base ⟨bs.toArray⟩ = .ok (ms)) :
    Runs (opt ms.isEmpty (5, bs)) (Inv M G H dc B 4)
      (Inv { M with memories := ms } G H dc B 5) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : ms = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with memories := ([] : List Limits) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_memories ha hid (hne hc) (hp _)

theorem runs_tags {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (ts : List Nat)
    (bs : List UInt8) (hM : M.tags = []) (hne : ts.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec tag "tag") 13 base ⟨bs.toArray⟩ = .ok (ts)) :
    Runs (opt ts.isEmpty (13, bs)) (Inv M G H dc B 5)
      (Inv { M with tags := ts } G H dc B 6) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : ts = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with tags := ([] : List Nat) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_tags ha hid (hne hc) (hp _)

theorem runs_globals {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (gs : List Global)
    (bs : List UInt8) (hM : M.globals = []) (hne : gs.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec global "global") 6 base ⟨bs.toArray⟩ = .ok (gs)) :
    Runs (opt gs.isEmpty (6, bs)) (Inv M G H dc B 6)
      (Inv { M with globals := gs } G H dc B 7) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : gs = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with globals := ([] : List Global) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_globals ha hid (hne hc) (hp _)

theorem runs_exports {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (es : List Export)
    (bs : List UInt8) (hM : M.exports = []) (hne : es.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec «export» "export") 7 base ⟨bs.toArray⟩ = .ok (es)) :
    Runs (opt es.isEmpty (7, bs)) (Inv M G H dc B 7)
      (Inv { M with exports := es } G H dc B 8) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : es = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with exports := ([] : List Export) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_exports ha hid (hne hc) (hp _)

theorem runs_elem {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (es : List Elem)
    (bs : List UInt8) (hM : M.elem = []) (hne : es.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec elem "element segment") 9 base ⟨bs.toArray⟩ = .ok (es.map (·, []))) :
    Runs (opt es.isEmpty (9, bs)) (Inv M G H dc B 9)
      (Inv { M with elem := es } G H dc B 10) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : es = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with elem := ([] : List Elem) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    exact step_elem ha hid (hne hc) (hp _)

theorem runs_data {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (ds : List Data)
    (bs : List UInt8) (hM : M.data = []) (hne : ds.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec data "data segment") 11 base ⟨bs.toArray⟩ = .ok (ds.map (·, []))) :
    Runs (opt ds.isEmpty (11, bs)) (Inv M G H dc B 12)
      (Inv { M with data := ds } G H dc B 13) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : ds = [] := List.isEmpty_iff.mp hc
    subst this
    have : { M with data := ([] : List Data) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  · subst hpl
    obtain ⟨a', e, hi, -⟩ := step_data ha hid (hne hc) (hp _)
    exact ⟨a', e, hi⟩

theorem runs_start {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} {B : List ByteArray} (st : Option Nat)
    (f : Nat → List UInt8) (hM : M.start = none)
    (hp : ∀ x base, st = some x → runPayload (u32 "function index") 8 base ⟨(f x).toArray⟩ = .ok x) :
    Runs (st.map fun x => (8, f x)).toList (Inv M G H dc B 8) (Inv { M with start := st } G H dc B 9) := by
  cases st with
  | none =>
    refine Runs.nil fun a ha => ?_
    have : { M with start := none } = M := by cases M; cases hM; rfl
    rw [this]; exact ha.mono (by omega)
  | some x =>
    refine Runs.single fun a s ha hid hpl => ?_
    have := hp x s.payloadOffset rfl
    rw [← hpl] at this
    exact step_start ha hid this

theorem runs_dataCount {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {B : List ByteArray} (ds : List Data) (hl : ds.length < 2 ^ 32) :
    Runs (opt ds.isEmpty (12, uleb ds.length)) (Inv M G H none B 10)
      (Inv M G H (if ds.isEmpty then none else some ds.length) B 11) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · simp only [hc, ↓reduceIte]; exact ha.mono (by omega)
  · have := runPayload_of_readsN (readsN_of_reads (reads_u32 "data count" hl)) 12 s.payloadOffset
    rw [← hpl] at this
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact step_dataCount ha hid this

theorem runs_code {M : Module} {G : List ImportGroup} {H : List (String × Nat × ByteArray)} {dc : Option Nat} (bodies : List (List UInt8))
    (hl : bodies.length < 2 ^ 32) (h : ∀ b ∈ bodies, b.length < 2 ^ 32) :
    Runs (opt bodies.isEmpty (10, uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)))
      (Inv M G H dc [] 11) (Inv M G H dc (bodies.map fun b => ⟨b.toArray⟩) 12) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : bodies = [] := List.isEmpty_iff.mp hc
    subst this
    exact ha.mono (by omega)
  · obtain ⟨L, hL, hLm⟩ := code_payload s.payloadOffset bodies hl h
    have hne : CountNZ s.payload := hpl ▸ ⟨_, _, rfl, by simpa using hc, hl⟩
    rw [← hpl] at hL
    obtain ⟨a', e, hi, -⟩ := step_code ha hid (s := s) hne (v := L) hL
    exact ⟨a', e, hLm ▸ hi⟩

/-! ## Assembly -/

theorem except_pure {ε α : Type} (x : α) : (pure x : Except ε α) = .ok x := rfl

theorem mapM_opt {c : Bool} {i : Nat} {e : Enc Unit} {bs : List UInt8}
    (h : Binary.run e = .ok { bytes := bs.toArray }) :
    (opt c (i, e)).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok (opt c (i, bs)) := by
  cases c
  · simp [opt, h, Except.map, List.mapM_cons, List.mapM_nil]
  · rfl

theorem mapM_start (st : Option Nat) (h : ∀ x, st = some x → x < 2 ^ 32) :
    ((st.map fun s => (8, Binary.sIdx s "function index")).toList).mapM
        (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok ((st.map fun (s : Nat) => (8, sleb s)).toList) := by
  cases st with
  | none => rfl
  | some x =>
    have := run_of_emits (emits_sIdx "function index" (h x rfl))
    simp [this, Except.map, List.mapM_cons, List.mapM_nil]

theorem countNZ_of_vec {α : Type} {f : α → Enc Unit} {l : List α} {bs : List UInt8}
    (hl : l.length < 2 ^ 32) (he : ∀ x ∈ l, ∃ b, Emits (f x) b) (h : Emits (Binary.vec f l) bs)
    (hne : l.isEmpty = false) : CountNZ bs := by
  obtain ⟨X, rfl⟩ := vec_prefix hl he h
  exact ⟨_, X, rfl, by simpa using hne, hl⟩

theorem mem_opt_fst {α : Type} {c : Bool} {i : Nat} {x : α} {p : Nat × α} (h : p ∈ opt c (i, x)) :
    p.1 = i := by
  cases c <;> simp_all [opt]

theorem writerSections_ids (m : Module) : ∀ p ∈ writerSections m, p.1 ≠ 0 ∧ p.1 < 256 := by
  intro p hp
  simp only [writerSections, List.mem_append] at hp
  rcases hp with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | (rw [mem_opt_fst h]; decide)
    | (cases hs : m.start <;> simp_all)

theorem forall2_of_map {g : Code → ByteArray} :
    ∀ {l : List (Nat × ByteArray)} {codes : List Code}, l.map (·.2) = codes.map g →
      (∀ c ∈ codes, ∀ x, BodyOK (x, g c) c) → List.Forall₂ BodyOK l codes
  | [], [], _, _ => .nil
  | p :: l, c :: codes, h, hc => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := hc c List.mem_cons_self p.1
    rw [← h.1] at this
    exact .cons this (forall2_of_map h.2 fun c' h' => hc c' (List.mem_cons_of_mem _ h'))
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- **Module readback.** If the writer succeeds on an output with no metadata and no import
groups, whose payload satisfies `Fits.module`, then `decodeModule` reads its bytes back: the
payload with type names erased, empty metadata, the decoder's normal encoding (no groups,
label names on), and no `outside`, `normalized` or `extras` entries. -/
theorem decodeModule_outputBytes (o : Output) (hf : Fits.module o.payload) (hmd : o.metadata = {})
    (hg : o.encoding.importGroups = []) {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = {} ∧ d.output.encoding = { importGroups := [], labelNames := true } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨m, md, ⟨groups, labels⟩⟩ := o
  simp only at hmd hg hf ⊢
  subst hmd hg
  have hcf : ∀ c ∈ m.code, Binary.codeBody c = pure (bodyOut c) ∧
      ∀ x, BodyOK (x, ⟨(bodyOut c).bytes⟩) c := fun c hc =>
    code_facts c (hf.code c hc).1 (hf.code c hc).2.1 (hf.code c hc).2.2
  have hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c) := fun c hc =>
    ⟨hasHints_false (hintFree_list _ (hf.code c hc).2.2), attachHints_nil _, (hcf c hc).1⟩
  -- the writer's run, as framed sections
  simp only [Binary.outputBytes, output_eq m labels hcode, Binary.run] at hb
  obtain ⟨r, hr, rfl⟩ : ∃ r, (do Binary.bytes header; (writerSections m).forM fun p => Binary.sect p.1 p.2 :
      Enc Unit).run {} = .ok ((), r) ∧ b = ⟨r.bytes⟩ := by
    revert hb
    cases (do Binary.bytes header; (writerSections m).forM fun p => Binary.sect p.1 p.2 :
      Enc Unit).run {} with
    | error e => intro hb; cases hb
    | ok p => intro hb; cases hb; exact ⟨p.2, rfl, rfl⟩
  obtain ⟨qs, hq, hsplit⟩ := splitModule_write (writerSections m)
    (fun p hp => (writerSections_ids m p hp).2) hr
  -- the bodies fit their `u32` sizes, since the writer succeeded
  have hbody : ∀ o ∈ m.code.map bodyOut, o.bytes.size < 2 ^ 32 := by
    intro o ho
    have hcne : m.code.isEmpty = false := by
      cases hc : m.code with
      | nil => rw [hc] at ho; cases ho
      | cons _ _ => rfl
    have hmem : (10, Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)) ∈
        writerSections m := by
      simp [writerSections, opt, hcne]
    obtain ⟨y, hy⟩ := mapM_ok_mem hq _ hmem
    simp only [Binary.run] at hy
    cases hrun : (Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)).run {} with
    | error e => rw [hrun] at hy; cases hy
    | ok q =>
      obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
      obtain ⟨s', r', h'⟩ := forM_ok_mem h₂ o ho
      obtain ⟨_, _, h₃, -⟩ := bind_ok_left h'
      exact u32_ok h₃
  -- each section's payload: its bytes, read back
  obtain ⟨bT, eT, rT⟩ := rb_types m.types hf.types_len hf.types
  have nT := countNZ_of_vec hf.types_len (fun t ht => ⟨_, (rb_recType t (hf.types t ht)).choose_spec.1⟩) eT
  have hImp : ∀ e ∈ m.imports.map Binary.ImportEntry.single, Fits.importEntry e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact hf.imports i hi
  have hImpLen : (m.imports.map Binary.ImportEntry.single).length < 2 ^ 32 := by
    simpa using hf.imports_len
  obtain ⟨bI, eI, rI⟩ := rb_importSection _ hImpLen hImp
  have nI := countNZ_of_vec hImpLen (fun e he => ⟨_, (rb_importEntry e (hImp e he)).choose_spec.1⟩) eI
  obtain ⟨bF, eF, rF⟩ := rb_functions m.functions hf.functions_len hf.functions
  have nF := countNZ_of_vec hf.functions_len
    (fun f hf' => ⟨_, emits_sIdx "type index" (hf.functions f hf')⟩) eF
  obtain ⟨bTb, eTb, rTb⟩ := rb_tableSection m.tables hf.tables_len hf.tables
  have nTb := countNZ_of_vec hf.tables_len
    (fun t ht => ⟨_, (rb_table t (hf.tables t ht)).choose_spec.1⟩) eTb
  have eTb' : Emits (Binary.vec tableEntry m.tables) bTb := eTb
  obtain ⟨bM, eM, rM⟩ := rb_memories m.memories hf.memories_len hf.memories
  have nM := countNZ_of_vec hf.memories_len
    (fun l hl => ⟨_, (rb_limits true l (hf.memories l hl)).choose_spec.1⟩) eM
  obtain ⟨bTg, eTg, rTg⟩ := rb_tags m.tags hf.tags_len hf.tags
  have nTg := countNZ_of_vec hf.tags_len
    (fun t ht => ⟨_, emits_seq (emits_byte 0) (emits_sIdx "type index" (hf.tags t ht))⟩) eTg
  obtain ⟨bG, eG, rG⟩ := rb_globalSection m.globals hf.globals_len hf.globals
  have nG := countNZ_of_vec hf.globals_len
    (fun g hg => ⟨_, (rb_global g (hf.globals g hg).1 (hf.globals g hg).2).choose_spec.1⟩) eG
  obtain ⟨bE, eE, rE⟩ := rb_exports m.exports hf.exports_len hf.exports
  have nE := countNZ_of_vec hf.exports_len (fun e he => ⟨_, emits_seq
    (rb_name e.name (hf.exports e he).1).choose_spec.1
    (emits_seq (emits_byte _) (emits_sIdx "export index" (hf.exports e he).2))⟩) eE
  obtain ⟨bEl, eEl, rEl⟩ := rb_elemSection m.elem hf.elem_len hf.elem
  have nEl := countNZ_of_vec hf.elem_len
    (fun e he => ⟨_, (rb_elem e (hf.elem e he)).choose_spec.1⟩) eEl
  obtain ⟨bD, eD, rD⟩ := rb_dataSection m.data hf.data_len hf.data
  have nD := countNZ_of_vec hf.data_len
    (fun d hd => ⟨_, (rb_data d (hf.data d hd)).choose_spec.1⟩) eD
  -- the code section
  let bodies := (m.code.map bodyOut).map fun o => o.bytes.toList
  have hbl : bodies.length < 2 ^ 32 := by simpa [bodies] using hf.code_len
  have hbs : ∀ x ∈ bodies, x.length < 2 ^ 32 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    simpa using hbody o ho
  have eC : Emits (Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut))
      (uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) := by
    have := emits_vec_flat (f := fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList)
      (g := fun (o : Out) => uleb o.bytes.size ++ o.bytes.toList)
      (by simpa using hf.code_len) fun o ho => emits_seq (emits_u32 "body size" (hbody o ho)) (emits_bytes _)
    simpa [bodies, List.flatMap_map] using this
  -- the payloads `splitModule` returns
  let PL : List (Nat × List UInt8) :=
    opt m.types.isEmpty (1, bT) ++ opt m.imports.isEmpty (2, bI) ++
    opt m.functions.isEmpty (3, bF) ++ opt m.tables.isEmpty (4, bTb) ++
    opt m.memories.isEmpty (5, bM) ++ opt m.tags.isEmpty (13, bTg) ++
    opt m.globals.isEmpty (6, bG) ++ opt m.exports.isEmpty (7, bE) ++
    (m.start.map fun (x : Nat) => (8, sleb x)).toList ++ opt m.elem.isEmpty (9, bEl) ++
    opt m.data.isEmpty (12, uleb m.data.length) ++
    opt m.code.isEmpty (10, uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) ++
    opt m.data.isEmpty (11, bD)
  have hq' : (writerSections m).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PL := by
    simp only [writerSections, List.mapM_append, mapM_opt (run_of_emits eT), mapM_opt (run_of_emits eI),
      mapM_opt (run_of_emits eF), mapM_opt (run_of_emits eTb'), mapM_opt (run_of_emits eM),
      mapM_opt (run_of_emits eTg), mapM_opt (run_of_emits eG), mapM_opt (run_of_emits eE),
      mapM_start m.start hf.start, mapM_opt (run_of_emits eEl),
      mapM_opt (run_of_emits (emits_u32 "data count" hf.data_len)), mapM_opt (run_of_emits eC),
      mapM_opt (run_of_emits eD), ok_bind, except_pure]
    rfl
  rw [hq'] at hq
  have hqs : PL = qs := Except.ok.inj hq
  rw [← hqs] at hsplit
  obtain ⟨rs, hrs, hrsm⟩ : ∃ rs, splitModule r.bytes.toList = .ok rs ∧ rs.map idp = PL := by
    revert hsplit
    cases splitModule r.bytes.toList with
    | error e => intro h; cases h
    | ok rs => intro h; exact ⟨rs, rfl, (Except.ok.inj h)⟩
  -- the section walk
  have hpI : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bI.toArray⟩ =
      .ok (m.imports.map fun i =>
        (some ([i], ImportGroup.single), ([] : List Normalized), ([] : List Outside))) := by
    intro base
    have := runPayload_of_readsN (readsN_of_reads rI) 2 base
    simpa [Function.comp_def, entryImports, Norm.importGroup] using this
  have hR := Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (runs_types (M := {}) (G := []) (H := []) (dc := none) (B := []) m.types bT rfl nT
      fun base => runPayload_of_readsN (readsN_of_reads rT) 1 base)
    (runs_imports m.imports bI rfl (fun h => nI (by simpa using h)) hpI))
    (runs_functions m.functions bF rfl nF
      fun base => runPayload_of_readsN (readsN_of_reads rF) 3 base))
    (runs_tables m.tables bTb rfl nTb fun base => runPayload_of_readsN rTb 4 base))
    (runs_memories m.memories bM rfl nM
      fun base => runPayload_of_readsN (readsN_of_reads rM) 5 base))
    (runs_tags m.tags bTg rfl nTg fun base => runPayload_of_readsN (readsN_of_reads rTg) 13 base))
    (runs_globals m.globals bG rfl nG fun base => runPayload_of_readsN rG 6 base))
    (runs_exports m.exports bE rfl nE fun base => runPayload_of_readsN (readsN_of_reads rE) 7 base))
    (runs_start m.start (fun x => sleb x) rfl fun x base hx =>
      runPayload_of_readsN (readsN_of_reads (reads_u32_sleb _ (hf.start x hx))) 8 base))
    (runs_elem m.elem bEl rfl nEl fun base => runPayload_of_readsN rEl 9 base))
    (runs_dataCount m.data hf.data_len))
    (runs_code bodies hbl hbs))
    (runs_data m.data bD rfl nD fun base => runPayload_of_readsN rD 11 base)
  have hce : bodies.isEmpty = m.code.isEmpty := by simp [bodies]
  rw [hce] at hR
  obtain ⟨a, hloop, hinv⟩ := hR rs hrsm {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun x hx => by cases hx), rfl, rfl⟩
  -- the checks after the walk, and the bodies
  have h0 : ∀ s ∈ rs, s.id ≠ 0 := by
    intro s hs
    have h1 : s.id ∈ (writerSections m).map (·.1) := by
      rw [← mapM_fst hq', ← hrsm, List.map_map]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
    rw [← hpe]
    exact (writerSections_ids m p hp).1
  have hbodies := decodeBodies_ok a m.code
    (forall2_of_map (g := fun c => ⟨(bodyOut c).bytes⟩) (by rw [hinv.bodies]; simp [bodies])
      fun c hc => (hcf c hc).2)
  obtain ⟨d, hd, h1, h2, h3, h4, h5, h6⟩ := decode_of_loop r.bytes.toList rs hrs h0 a hloop _ _ _ hinv
    (by simp [bodies, hf.functions_code]) rfl m.code hbodies
  refine ⟨d, by simpa using hd, ?_, h2, h3, h4, h5, h6⟩
  rw [h1]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

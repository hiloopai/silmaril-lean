module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

@[expose] public section

/-! # Proofs: the production writer's frame around several function bodies -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Binary
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)
open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Binary.MultiFnFrame

/-! ## Writer steps -/

theorem emits_bytes (l : List UInt8) : Emits (bytes l) l := fun _ => rfl

theorem emits_pure : Emits (pure () : Enc Unit) [] := fun s => by simp; rfl

theorem emits_bind {e₁ e₂ : Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e₁ b₁) (h₂ : Emits e₂ b₂) :
    Emits (do e₁; e₂) (b₁ ++ b₂) := by
  intro s
  rw [StateT.run_bind, h₁ s]
  simp only [bind, Except.bind]
  rw [h₂]
  simp [Array.append_assoc]

theorem emits_u32 {n : Nat} (w : String) (h : n < 2 ^ 32) : Emits (Binary.u32 n w) (uleb n) := by
  intro s
  have h' : n < 4294967296 := h
  simp only [Binary.u32, u32?, h', ↓reduceIte]
  rfl

theorem emits_forM {α : Type} {f : α → Enc Unit} {g : α → List UInt8} :
    ∀ (l : List α), (∀ x ∈ l, Emits (f x) (g x)) → Emits (l.forM f) (l.flatMap g)
  | [], _ => by simpa using emits_pure
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := emits_forM xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa [List.forM_cons] using emits_bind hx hxs

theorem emits_vec {α : Type} {f : α → Enc Unit} {g : α → List UInt8} {l : List α}
    (hl : l.length < 2 ^ 32) (h : ∀ x ∈ l, Emits (f x) (g x)) : Emits (vec f l) (vecBytes g l) :=
  emits_bind (emits_u32 _ hl) (emits_forM l h)

theorem emits_unless {b : Bool} {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) :
    Emits (unless b do e) (if b then [] else bs) := by
  cases b
  · simpa using h
  · simpa using emits_pure

theorem emits_sIdx {n : Nat} (w : String) (h : n < 2 ^ 32) : Emits (sIdx n w) (sleb n) := by
  intro s
  have h' : n < 4294967296 := h
  simp only [sIdx, h', ↓reduceIte]
  rfl

theorem emits_name {s : String} (h : s.toUTF8.size < 2 ^ 32) :
    Emits (name s) (uleb s.toUTF8.size ++ s.toUTF8.toList) :=
  emits_bind (emits_u32 _ h) (emits_bytes _)

theorem emits_byte (n : Nat) : Emits (byte n) [n.toUInt8] := fun _ => rfl

theorem emits_valType {v : BValType} (h : numVal v = true) : Emits (valType v) [valByte v] := by
  cases v <;> simp [numVal] at h <;> exact emits_byte _

theorem emits_shellRec {ps rs : List BValType} (hp : ∀ v ∈ ps, numVal v = true)
    (hr : ∀ v ∈ rs, numVal v = true) (hpl : ps.length < 2 ^ 32) (hrl : rs.length < 2 ^ 32) :
    Emits (recType (shellRec ps rs)) (recBytes (shellRec ps rs)) := by
  have e1 : Emits (vec (fun (p : Option String × BValType) => valType p.2)
      (ps.map fun p => (none, p))) (vecBytes (fun p => [valByte p.2]) (ps.map fun p => (none, p))) :=
    emits_vec (by simpa using hpl) (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact emits_valType (hp v hv))
  have e2 : Emits (vec valType rs) (vecBytes (fun v => [valByte v]) rs) :=
    emits_vec hrl (fun x hx => emits_valType (hr x hx))
  have := emits_bind (emits_bind (emits_byte 0x60) e1) e2
  simpa [recType, shellRec, subType, describedCompType, compType, funcType, recBytes] using this

theorem emits_export {e : Export} (hk : e.kind = .func) (hn : e.name.toUTF8.size < 2 ^ 32)
    (hi : e.index < 2 ^ 32) :
    Emits (do name e.name; byte (externKindByte e.kind); sIdx e.index "export index")
      (exportBytes e) := by
  have := emits_bind (emits_bind (emits_name hn) (emits_byte (externKindByte e.kind)))
    (emits_sIdx "export index" hi)
  simpa [exportBytes, hk, externKindByte] using this

theorem coalesce_le : ∀ (ls : List BValType), ∀ r ∈ coalesceLocals ls, r.1 ≤ ls.length ∧ r.2 ∈ ls
  | [], r, hr => by simp [coalesceLocals] at hr
  | t :: ts, r, hr => by
    have ih := coalesce_le ts
    unfold coalesceLocals at hr
    split at hr
    · rename_i n t' rest heq
      have h0 := ih (n, t') (by rw [heq]; exact List.mem_cons_self)
      split at hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp at h0 ⊢; omega
        · have := ih r (by rw [heq]; exact List.mem_cons_of_mem _ hr)
          exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨by simp; omega, List.mem_cons_of_mem _ h0.2⟩
          · have := ih r (by rw [heq]; exact List.mem_cons_of_mem _ hr)
            exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
    · rename_i heq
      simp at hr; subst hr; simp

theorem coalesce_length_le : ∀ (ls : List BValType), (coalesceLocals ls).length ≤ ls.length
  | [] => by simp [coalesceLocals]
  | t :: ts => by
    have ih := coalesce_length_le ts
    unfold coalesceLocals
    split
    · rename_i n t' rest heq
      rw [heq] at ih
      split <;> simp at ih ⊢ <;> omega
    · simp

theorem emits_locals {ls : List BValType} (hl : ls.length < 2 ^ 32)
    (hn : ∀ v ∈ ls, numVal v = true) :
    Emits (vec (fun (x : Nat × BValType) => do u32 x.1 "local count"; valType x.2)
      (coalesceLocals ls)) (localsBytes ls) :=
  emits_vec (lt_of_le_of_lt (coalesce_length_le ls) hl) (fun r hr => by
    have h := coalesce_le ls r hr
    exact emits_bind (emits_u32 _ (lt_of_le_of_lt h.1 hl)) (emits_valType (hn _ h.2)))

/-! ## `output` with no metadata, as a list of sections

Restated from the read-back topic's proof module (`Decode/Readback/ModuleRoundtrip`), which this
topic does not import. -/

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
      (do Binary.bytes Decode.header; (writerSections m).forM fun p => Binary.sect p.1 p.2) := by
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
        bind_assoc, bind_pure_unit, Decode.header]
      rfl
    · rintro ⟨c, k⟩ hx
      obtain ⟨h1, h2, h3⟩ := hcode c (mem_of_mem_zipIdx hx)
      simp [h1, h2, h3]


theorem output_eq_names (m : Module) (N : Names) (labels : Bool)
    (hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c)) :
    Binary.output { payload := m, metadata := { names := N }, encoding := { importGroups := [], labelNames := labels } } =
      (do Binary.bytes Decode.header; (writerSections m).forM fun p => Binary.sect p.1 p.2
          Binary.nameSection N labels) := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only at hcode
  cases start <;>
  · simp (config := { zeta := false }) only [Binary.output, ite_jp, importEntries_nil, pure_bind]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_zipIdx_pure (g := bodyOut)]
    · simp (config := { zeta := false }) only [pure_bind, List.zipIdx_map,
        List.filterMap_map, Function.comp_def, Prod.map, bodyOut_hints,
        List.find?_nil, Option.map_none, Option.getD_none, Array.toList_empty, ↓reduceIte, List.isEmpty_nil]
      simp only [Binary.hintPayloads, List.filterMap_nil, Option.map_none, filterMap_none,
        codeMetadataSection_nil, pure_bind, ite_seq, writerSections, listForM_append,
        forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
        bind_assoc, bind_pure_unit, Decode.header]
      rfl
    · rintro ⟨c, k⟩ hx
      obtain ⟨h1, h2, h3⟩ := hcode c (mem_of_mem_zipIdx hx)
      simp [h1, h2, h3]

/-! ## The shell's sections -/

theorem run_of_emits {e : Enc Unit} {bs : List UInt8} (h : Emits e bs) :
    Binary.run e = .ok { bytes := bs.toArray } := by
  unfold Binary.run; rw [h]; simp; rfl

theorem sub_run {e : Enc Unit} {o : Out} (h : Binary.run e = .ok o) (s : Out) :
    (sub e).run s = .ok (o, s) := by
  unfold sub; rw [h]; rfl

theorem emits_sect {id : Nat} {content : Enc Unit} {o : Out} (h : Binary.run content = .ok o)
    (hs : o.bytes.size < 2 ^ 32) :
    Emits (sect id content) ([id.toUInt8] ++ uleb o.bytes.size ++ o.bytes.toList) := by
  intro s
  unfold sect
  rw [StateT.run_bind, sub_run h s]
  simp only [bind, Except.bind]
  exact emits_bind (emits_bind (emits_bytes _) (emits_u32 _ hs)) (emits_bytes _) s

theorem emits_sect' {id : Nat} {content : Enc Unit} {cb : List UInt8} (h : Emits content cb)
    (hs : cb.length < 2 ^ 32) :
    Emits (sect id content) ([id.toUInt8] ++ uleb cb.length ++ cb) := by
  have := emits_sect (id := id) (run_of_emits h) (by simpa using hs)
  simpa using this

theorem codeBody_pure {c : Code} {bb : List UInt8} (he : Emits (Binary.expr c.body) bb)
    (hl : c.locals.length < 2 ^ 32) (hn : ∀ v ∈ c.locals, numVal v = true) :
    Binary.codeBody c = pure { bytes := (funcBytes c.locals bb).toArray } := by
  have h := emits_bind (emits_locals hl hn) he
  unfold codeBody sub
  rw [run_of_emits h]
  rfl

theorem bodyOut_eq {c : Code} {bb : List UInt8} (he : Emits (Binary.expr c.body) bb)
    (hl : c.locals.length < 2 ^ 32) (hn : ∀ v ∈ c.locals, numVal v = true) :
    bodyOut c = { bytes := (funcBytes c.locals bb).toArray } := by
  unfold bodyOut; rw [codeBody_pure he hl hn]; rfl

theorem codeBodies {cs : List Code} {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) cs bbs)
    (hl : ∀ c ∈ cs, c.locals.length < 2 ^ 32) (hn : ∀ c ∈ cs, ∀ v ∈ c.locals, numVal v = true) :
    ∀ c ∈ cs, Binary.codeBody c = pure (bodyOut c) := by
  induction he with
  | nil => intro c hc; cases hc
  | @cons c bb cs bbs h₁ _ ih =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have hl' := hl c' List.mem_cons_self
      have hn' := hn c' List.mem_cons_self
      rw [codeBody_pure h₁ hl' hn', bodyOut_eq h₁ hl' hn']
    · exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        (fun c hc => hn c (List.mem_cons_of_mem _ hc)) c' hc'

theorem codeVec_bytes {cs : List Code} {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) cs bbs)
    (hl : ∀ c ∈ cs, c.locals.length < 2 ^ 32) (hn : ∀ c ∈ cs, ∀ v ∈ c.locals, numVal v = true)
    (hb : ∀ p ∈ cs.zip bbs, (funcBytes p.1.locals p.2).length < 2 ^ 32) :
    ∀ x ∈ cs.map bodyOut, Emits (do Binary.u32 x.bytes.size "body size"; Binary.bytes x.bytes.toList)
      (uleb x.bytes.size ++ x.bytes.toList) := by
  induction he with
  | nil => intro x hx; cases hx
  | @cons c bb cs bbs h₁ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hl' := hl c List.mem_cons_self
      have hn' := hn c List.mem_cons_self
      rw [bodyOut_eq h₁ hl' hn']
      have hb' := hb (c, bb) (by simp)
      exact emits_bind (emits_u32 _ (by simpa using hb')) (emits_bytes _)
    · exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
        (fun c hc => hn c (List.mem_cons_of_mem _ hc))
        (fun p hp => hb p (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)) x hx

theorem codeVec_flat {cs : List Code} {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) cs bbs)
    (hl : ∀ c ∈ cs, c.locals.length < 2 ^ 32) (hn : ∀ c ∈ cs, ∀ v ∈ c.locals, numVal v = true) :
    (cs.map bodyOut).flatMap (fun x => uleb x.bytes.size ++ x.bytes.toList) =
      (List.zipWith (fun c bb => entryBytes c.locals bb) cs bbs).flatten := by
  induction he with
  | nil => rfl
  | @cons c bb cs bbs h₁ _ ih =>
    have hl' := hl c List.mem_cons_self
    have hn' := hn c List.mem_cons_self
    simp only [List.map_cons, List.flatMap_cons, List.zipWith_cons_cons, List.flatten_cons]
    rw [ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
      (fun c hc => hn c (List.mem_cons_of_mem _ hc)), bodyOut_eq h₁ hl' hn']
    simp [entryBytes]

theorem emits_opt_sect {c : Bool} {id : Nat} {content : Enc Unit} {cb : List UInt8}
    (h : Emits content cb) (hs : cb.length < 2 ^ 32) :
    Emits ((opt c (id, content)).forM fun p => Binary.sect p.1 p.2)
      (sectBytes (!c) id.toUInt8 cb) := by
  rw [forM_opt]
  cases c
  · simpa [sectBytes] using emits_sect' (id := id) h hs
  · simpa [sectBytes] using emits_pure

theorem types_emit {P : Target.Module} (hs : Shell P) (hf : ∀ r ∈ P.types, ∀ s ∈ r.toList, ∀ ft,
      s.2.typ = .func ft → ft.params.size < 2 ^ 32 ∧ ft.results.size < 2 ^ 32) :
    ∀ r ∈ P.types, Emits (Binary.recType r) (recBytes r) := by
  intro r hr
  obtain ⟨ps, rs, rfl, hp, hrr⟩ := hs.types r hr
  have ha := hf _ hr (none, { typ := .func { params := (ps.map fun p => (none, p)).toArray, results := rs.toArray }, supertype := none, final := true }) (by simp [shellRec]) _ rfl
  exact emits_shellRec hp hrr (by simpa using ha.1) (by simpa using ha.2)

/-- The header and the payload sections emit the shell's bytes. -/
theorem emits_writer_shell {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hf : Fits P bbs) :
    Emits (do Binary.bytes Decode.header; (writerSections P).forM fun p => Binary.sect p.1 p.2)
      (shellBytes P bbs) := by
  have eT := emits_opt_sect (c := P.types.isEmpty) (id := 1)
    (emits_vec hf.types_len (types_emit hs hf.arity)) hf.type_sec
  have eF := emits_opt_sect (c := P.functions.isEmpty) (id := 3)
    (emits_vec hf.functions_len (fun n hn => emits_sIdx (n := n) "type index" (hf.fun_idx n hn)))
    hf.func_sec
  have eE := emits_opt_sect (c := P.exports.isEmpty) (id := 7)
    (emits_vec hf.exports_len (fun e he' =>
      emits_export (hs.exports e he') (hf.names e he') (hf.export_idx e he'))) hf.export_sec
  have hcv := emits_vec (f := fun (o : Out) => do Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList)
    (g := fun x => uleb x.bytes.size ++ x.bytes.toList) (l := P.code.map bodyOut)
    (by simpa using hf.code_len) (codeVec_bytes he hf.locals hs.locals hf.bodies)
  have hcv' : vecBytes (fun x => uleb x.bytes.size ++ x.bytes.toList) (P.code.map bodyOut) =
      codeContent P bbs := by
    simp only [vecBytes, codeContent, List.length_map, codeVec_flat he hf.locals hs.locals]
  rw [hcv'] at hcv
  have eC := emits_opt_sect (c := P.code.isEmpty) (id := 10) hcv hf.code_sec
  have hsec : writerSections P = opt P.types.isEmpty (1, Binary.vec Binary.recType P.types) ++
      opt P.functions.isEmpty (3, Binary.vec (Binary.sIdx · "type index") P.functions) ++
      opt P.exports.isEmpty (7, Binary.vec (fun e => do
        Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
        Binary.sIdx e.index "export index") P.exports) ++
      opt P.code.isEmpty (10, Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (P.code.map bodyOut)) := by
    simp [writerSections, hs.imports, hs.tables, hs.memories, hs.tags, hs.globals, hs.start,
      hs.elem, hs.data, opt]
  have eS : Emits ((writerSections P).forM fun p => Binary.sect p.1 p.2)
      (sectBytes (!P.types.isEmpty) (Nat.toUInt8 1) (vecBytes recBytes P.types) ++
        sectBytes (!P.functions.isEmpty) (Nat.toUInt8 3) (vecBytes (fun (n : Nat) => sleb ↑n) P.functions) ++
        sectBytes (!P.exports.isEmpty) (Nat.toUInt8 7) (vecBytes exportBytes P.exports) ++
        sectBytes (!P.code.isEmpty) (Nat.toUInt8 10) (codeContent P bbs)) := by
    rw [hsec, listForM_append, listForM_append, listForM_append]
    exact emits_bind (emits_bind (emits_bind eT eF) eE) eC
  have eAll := emits_bind (emits_bytes Decode.header) eS
  convert eAll using 1
  simp [shellBytes, Decode.header, typeContent, funcContent, exportContent]

theorem hcode_of {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) :
    ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c) := fun c hc =>
  ⟨(hh c hc).1, (hh c hc).2, codeBodies he hf.locals hs.locals c hc⟩

/-- **The writer equation** on the shell. -/
theorem moduleBytes_shell {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) :
    Binary.moduleBytes P = .ok ⟨(shellBytes P bbs).toArray⟩ := by
  unfold Binary.moduleBytes Binary.outputBytes
  rw [show ({ payload := P } : Output) =
    { payload := P, metadata := {}, encoding := { importGroups := [], labelNames := true } } from rfl,
    output_eq P true (hcode_of hs he hh hf), run_of_emits (emits_writer_shell hs he hf)]
  rfl

/-- **The writer equation with names**: the shell, then the `name` section's bytes `nb`. -/
theorem outputBytes_named_shell {P : Target.Module} (hs : Shell P) {bbs : List (List UInt8)}
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {N : Names} {labels : Bool} {nb : List UInt8}
    (hn : Emits (Binary.nameSection N labels) nb) :
    Binary.outputBytes { payload := P, metadata := { names := N }, encoding := { labelNames := labels } } =
      .ok ⟨(shellBytes P bbs ++ nb).toArray⟩ := by
  unfold Binary.outputBytes
  rw [show ({ labelNames := labels } : Target.Encoding) = { importGroups := [], labelNames := labels } from rfl,
    output_eq_names P N labels (hcode_of hs he hh hf)]
  have h := emits_bind (emits_writer_shell hs he hf) hn
  simp only [bind_assoc] at h
  rw [run_of_emits h]
  rfl

/-! ## The `name` section -/

theorem nameSection_eq (n : Names) (labels : Bool) :
    Binary.nameSection n labels = (do
      let o ← sub (nameBody n labels)
      unless o.bytes.isEmpty do customSection "name" (bytes o.bytes.toList)) := rfl

theorem name_size : "name".toUTF8.size = 4 := by kernel_rfl

theorem name_name_bytes : uleb "name".toUTF8.size ++ "name".toUTF8.toList = [4, 110, 97, 109, 101] := by
  kernel_rfl

/-- The `name` section emits `nameSecBytes c` when its content writer emits `c`. -/
theorem emits_nameSection {n : Names} {labels : Bool} {c : List UInt8} (h : Emits (nameBody n labels) c)
    (hl : c.length + 5 < 2 ^ 32) : Emits (Binary.nameSection n labels) (nameSecBytes c) := by
  intro s
  rw [nameSection_eq, StateT.run_bind, sub_run (run_of_emits h) s]
  simp only [bind, Except.bind]
  cases hc : c with
  | nil => simp [nameSecBytes]; rfl
  | cons x xs =>
    have hne : ({ bytes := (x :: xs).toArray } : Out).bytes.isEmpty = false := by simp
    have hcont : Emits (do name "name"; bytes (x :: xs)) ([4, 110, 97, 109, 101] ++ (x :: xs)) := by
      rw [← name_name_bytes]; exact emits_bind (emits_name (by rw [name_size]; decide)) (emits_bytes _)
    have hlen : ([4, 110, 97, 109, 101] ++ (x :: xs)).length = (x :: xs).length + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hsec := emits_sect' (id := 0) hcont (by rw [hlen, ← hc]; exact hl)
    rw [hlen] at hsec
    simp only [hne, Bool.false_eq_true, ↓reduceIte, customSection]
    simpa [nameSecBytes] using hsec s

/-! ## The signed writer's indices are `u32`s -/

theorem sleb_nat_small {n : Nat} (h : n < 64) : sleb (n : Int) = [n.toUInt8] := by
  rw [sleb]
  have : -64 ≤ (n : Int) ∧ (n : Int) < 64 := ⟨by omega, by omega⟩
  simp only [this, and_self, ↓reduceIte, List.cons.injEq, and_true]
  congr 1
  omega

theorem sleb_nat_big {n : Nat} (h : 64 ≤ n) :
    sleb (n : Int) = (128 + n % 128).toUInt8 :: sleb ((n / 128 : Nat) : Int) := by
  rw [sleb]
  have : ¬ (-64 ≤ (n : Int) ∧ (n : Int) < 64) := by omega
  simp only [this, ↓reduceIte, List.cons.injEq]
  refine ⟨?_, ?_⟩ <;> congr 1

theorem un_sleb_base {N : Nat} (hN : 2 ^ N ≤ 64) : ∀ n : Nat, n < 2 ^ N →
    Silmaril.Wasm.Binary.UN N (sleb (n : Int)) n := by
  intro n hn
  rw [sleb_nat_small (by omega)]
  have h := Silmaril.Wasm.Binary.UN.byte (N := N) n.toUInt8 (by simp; omega) (by simp; omega)
  simpa [Nat.mod_eq_of_lt (show n < 256 by omega)] using h

theorem un_sleb_step {N : Nat} (hN : 7 < N)
    (ih : ∀ m : Nat, m < 2 ^ (N - 7) → Silmaril.Wasm.Binary.UN (N - 7) (sleb (m : Int)) m) :
    ∀ n : Nat, n < 2 ^ N → Silmaril.Wasm.Binary.UN N (sleb (n : Int)) n := by
  intro n hn
  by_cases hs : n < 64
  · rw [sleb_nat_small hs]
    have h := Silmaril.Wasm.Binary.UN.byte (N := N) n.toUInt8 (by simp; omega)
      (by simp [Nat.mod_eq_of_lt (show n < 256 by omega)]; omega)
    simpa [Nat.mod_eq_of_lt (show n < 256 by omega)] using h
  · rw [sleb_nat_big (by omega)]
    have hq : n / 128 < 2 ^ (N - 7) := by
      have : 2 ^ N = 2 ^ (N - 7) * 128 := by
        rw [show N = (N - 7) + 7 from by omega, Nat.pow_add]; simp
      rw [this] at hn; omega
    have hb : ((128 + n % 128).toUInt8).toNat = 128 + n % 128 := by
      simp [Nat.mod_eq_of_lt (show 128 + n % 128 < 256 by omega)]
    have h := Silmaril.Wasm.Binary.UN.cont (N := N) (128 + n % 128).toUInt8 (by rw [hb]; omega) hN
      (ih (n / 128) hq)
    rw [hb] at h
    have e : 2 ^ 7 * (n / 128) + (128 + n % 128 - 2 ^ 7) = n := by omega
    rwa [e] at h

theorem sleb_U32 {n : Nat} (h : n < 2 ^ 32) : Silmaril.Wasm.Binary.U32 (sleb (n : Int)) n :=
  un_sleb_step (N := 32) (by decide) (un_sleb_step (N := 25) (by decide)
    (un_sleb_step (N := 18) (by decide) (un_sleb_step (N := 11) (by decide)
      (un_sleb_base (N := 4) (by decide))))) n h

/-! ## Grammar helpers -/

section Grammar

open Silmaril.Wasm.Binary

theorem seq_of_forall₂ {α β : Type} {G : Bytes → β → Prop} {R : α → β → Prop} {g : α → List UInt8}
    (hG : ∀ a b, R a b → G (g a) b) {l : List α} {bs : List β} (h : List.Forall₂ R l bs) :
    Seq G (l.flatMap g) bs := by
  induction h with
  | nil => exact Seq.nil
  | cons hab _ ih => simpa using Seq.cons (hG _ _ hab) ih

theorem vec_of_forall₂ {α β : Type} {G : Bytes → β → Prop} {R : α → β → Prop} {g : α → List UInt8}
    (hG : ∀ a b, R a b → G (g a) b) {l : List α} {bs : List β} (h : List.Forall₂ R l bs)
    (hl : l.length < 2 ^ 32) : Vec G (vecBytes g l) bs := by
  have hlen := h.length_eq
  exact Vec.mk (hlen ▸ Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hl) (seq_of_forall₂ hG h)

theorem section_of {α : Type} {N : UInt8} {G : Bytes → List α → Prop} {present : Bool} {c : Bytes}
    {xs : List α} (hp : present = !xs.isEmpty) (hG : G c xs) (hc : c.length < 2 ^ 32) :
    Section N G (sectBytes present N c) xs := by
  cases xs with
  | nil => subst hp; exact Section.empty
  | cons x xs =>
    subst hp
    simpa [sectBytes] using Section.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hc) rfl hG

theorem mapRes_forall₂ {α β : Type} {f : α → Bridge.Res β} :
    ∀ {l : List α} {bs : List β}, Bridge.mapRes f l = .ok bs → List.Forall₂ (fun a b => f a = .ok b) l bs
  | [], bs, h => by cases h; exact List.Forall₂.nil
  | a :: l, bs, h => by
    simp only [Bridge.mapRes, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs' hbs
        cases h
        exact List.Forall₂.cons hb (mapRes_forall₂ hbs)

theorem numVal_core {v : BValType} (h : numVal v = true) :
    ∃ cv, Bridge.toCoreVal v = .ok cv ∧ Silmaril.Wasm.Binaryen.Exe.encValType cv = .ok [valByte v] := by
  cases v <;> simp [numVal] at h <;> exact ⟨_, rfl, rfl⟩

theorem encList_vals : ∀ {vs : List BValType} {cvs : List Silmaril.Wasm.ValType},
    (∀ v ∈ vs, numVal v = true) → Bridge.mapRes Bridge.toCoreVal vs = .ok cvs →
    Silmaril.Wasm.Binaryen.Exe.encList Silmaril.Wasm.Binaryen.Exe.encValType cvs = .ok (vs.flatMap fun v => [valByte v])
  | [], cvs, _, h => by cases h; rfl
  | v :: vs, cvs, hn, h => by
    obtain ⟨cv, hcv, henc⟩ := numVal_core (hn v List.mem_cons_self)
    simp only [Bridge.mapRes, hcv, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i cvs' hcvs
      cases h
      have ih := encList_vals (fun w hw => hn w (List.mem_cons_of_mem _ hw)) hcvs
      simp [Silmaril.Wasm.Binaryen.Exe.encList, henc, ih]; rfl

theorem encVec_vals {vs : List BValType} {cvs : List Silmaril.Wasm.ValType}
    (hn : ∀ v ∈ vs, numVal v = true) (h : Bridge.mapRes Bridge.toCoreVal vs = .ok cvs)
    (hl : vs.length < 2 ^ 32) :
    Silmaril.Wasm.Binaryen.Exe.encVec Silmaril.Wasm.Binaryen.Exe.encValType cvs = .ok (vecBytes (fun v => [valByte v]) vs) := by
  have hlen := (mapRes_forall₂ h).length_eq
  have hl' : cvs.length < 4294967296 := hlen ▸ hl
  simp [Silmaril.Wasm.Binaryen.Exe.encVec, Silmaril.Wasm.Binaryen.Exe.encU32, hl', encList_vals hn h, vecBytes, hlen,
    Silmaril.Wasm.Wax.Full.Bridge.uleb_eq_encU, pure, Except.pure, bind, Except.bind]

theorem mapRes_none {f : Option String × BValType → Bridge.Res Silmaril.Wasm.ValType}
    (hf : ∀ v, f (none, v) = Bridge.toCoreVal v) :
    ∀ ps : List BValType, Bridge.mapRes f (ps.map fun p => ((none : Option String), p)) =
      Bridge.mapRes Bridge.toCoreVal ps
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, Bridge.mapRes, hf p]
    rw [mapRes_none hf ps]

theorem mapRes_params (ps : List BValType) :
    Bridge.mapRes (fun p => do Bridge.toCoreVal (← Bridge.unannotated "parameter name" p))
      (ps.map fun p => ((none : Option String), p)) = Bridge.mapRes Bridge.toCoreVal ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, Bridge.mapRes]
    rw [ih]
    rfl

theorem toCoreFunc_shell (ps rs : List BValType) :
    Bridge.toCoreFunc { params := (List.map (fun p => (none, p)) ps).toArray, results := rs.toArray } =
      (do let a ← Bridge.mapRes Bridge.toCoreVal ps; let b ← Bridge.mapRes Bridge.toCoreVal rs
          .ok ⟨a, b⟩) := by
  simp only [Bridge.toCoreFunc, mapRes_params]

theorem toCoreRec_shell {ps rs : List BValType} {cr : Silmaril.Wasm.RecType}
    (h : Bridge.toCoreRec (shellRec ps rs) = .ok cr) :
    ∃ cps crs, Bridge.mapRes Bridge.toCoreVal ps = .ok cps ∧ Bridge.mapRes Bridge.toCoreVal rs = .ok crs ∧
      cr = ⟨[⟨true, [], .func ⟨cps, crs⟩⟩]⟩ := by
  simp only [Bridge.toCoreRec, shellRec, List.toList_toArray, Bridge.mapRes, Bridge.unannotated,
    Bridge.toCoreSub, Bridge.toCoreComp, bind, Except.bind] at h
  generalize hF : Bridge.toCoreFunc _ = F at h
  have eF := hF.symm.trans (toCoreFunc_shell ps rs)
  subst eF
  cases hp : Bridge.mapRes Bridge.toCoreVal ps with
  | error e => simp [hp, bind, Except.bind] at h
  | ok cps =>
    cases hr : Bridge.mapRes Bridge.toCoreVal rs with
    | error e => simp [hp, hr, bind, Except.bind] at h
    | ok crs =>
      simp [hp, hr, bind, Except.bind] at h
      exact ⟨cps, crs, rfl, rfl, h.symm⟩

end Grammar


section Sections

open Silmaril.Wasm.Binary

theorem forall₂_isEmpty {α β : Type} {R : α → β → Prop} {l : List α} {bs : List β}
    (h : List.Forall₂ R l bs) : l.isEmpty = bs.isEmpty := by
  cases h <;> rfl

theorem forall₂_and_mem {α β : Type} {R : α → β → Prop} {Q : α → Prop} :
    ∀ {l : List α} {bs : List β}, List.Forall₂ R l bs → (∀ a ∈ l, Q a) →
      List.Forall₂ (fun a b => Q a ∧ R a b) l bs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hq => .cons ⟨hq _ List.mem_cons_self, h⟩
      (forall₂_and_mem t fun a ha => hq a (List.mem_cons_of_mem _ ha))

theorem seq_of_map {α β : Type} {G : Bytes → β → Prop} {g : α → List UInt8} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, G (g a) (f a)) → Seq G (l.flatMap g) (l.map f)
  | [], _ => Seq.nil
  | a :: l, h => by
    simpa using Seq.cons (h a List.mem_cons_self) (seq_of_map fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem vec_of_map {α β : Type} {G : Bytes → β → Prop} {g : α → List UInt8} {f : α → β}
    {l : List α} (h : ∀ a ∈ l, G (g a) (f a)) (hl : l.length < 2 ^ 32) :
    Vec G (vecBytes g l) (l.map f) := by
  have hu : U32 (uleb l.length) (l.map f).length := by
    rw [List.length_map]; exact Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hl
  exact Vec.mk hu (seq_of_map h)

/-! ### Types -/

theorem recBytes_shell (ps rs : List BValType) :
    recBytes (shellRec ps rs) =
      [0x60] ++ vecBytes (fun v => [valByte v]) ps ++ vecBytes (fun v => [valByte v]) rs := by
  simp only [recBytes, shellRec, vecBytes, List.toList_toArray, List.length_map]
  congr 3
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem recType_shell {r : BRecType} {cr : Silmaril.Wasm.RecType}
    (hs : ∃ ps rs, r = shellRec ps rs ∧ (∀ v ∈ ps, numVal v = true) ∧ (∀ v ∈ rs, numVal v = true))
    (ha : ∀ s ∈ r.toList, ∀ ft, s.2.typ = .func ft → ft.params.size < 2 ^ 32 ∧ ft.results.size < 2 ^ 32)
    (h : Bridge.toCoreRec r = .ok cr) : Core.RecType Core.Forms.all (recBytes r) cr := by
  obtain ⟨ps, rs, rfl, hp, hr⟩ := hs
  obtain ⟨cps, crs, hcp, hcr, rfl⟩ := toCoreRec_shell h
  obtain ⟨hlp, hlr⟩ := ha _ (by simp only [shellRec, List.toList_toArray]; exact List.mem_singleton_self _) _ rfl
  simp only [List.size_toArray, List.length_map] at hlp hlr
  apply Silmaril.Wasm.Binaryen.Exe.encRecType_sound
  rw [recBytes_shell]
  simp [Silmaril.Wasm.Binaryen.Exe.encRecType, Silmaril.Wasm.Binaryen.Exe.encSubType,
    Silmaril.Wasm.Binaryen.Exe.encCompType, Silmaril.Wasm.Binaryen.Exe.encFuncType,
    encVec_vals hp hcp hlp, encVec_vals hr hcr hlr, bind, Except.bind, pure, Except.pure]

theorem typeSec_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {tys : List Silmaril.Wasm.RecType} (h : Bridge.mapRes Bridge.toCoreRec P.types = .ok tys) :
    Core.TypeSec Core.Forms.all (sectBytes (!P.types.isEmpty) 1 (typeContent P)) tys := by
  have h2 := forall₂_and_mem (Q := fun r => r ∈ P.types) (mapRes_forall₂ h) fun _ h => h
  refine section_of (by rw [forall₂_isEmpty h2]) ?_ hf.type_sec
  exact vec_of_forall₂ (fun r _ hr => recType_shell (hs.types r hr.1) (hf.arity r hr.1) hr.2) h2
    hf.types_len

/-! ### Functions and exports -/

theorem index_of {k : Silmaril.Wasm.IndexKind} {t : Nat} {x : Silmaril.Wasm.Idx k} {w : String}
    (h : Bridge.toCoreIdx w t = .ok x) : Index (sleb (t : Int)) x := by
  unfold Bridge.toCoreIdx at h
  split at h
  · rename_i ht; cases h; exact sleb_U32 ht
  · cases h

theorem funcSec_shell {P : Target.Module} {bbs : List (List UInt8)} (hf : Fits P bbs)
    {xs : List Silmaril.Wasm.TypeIdx}
    (h : List.Forall₂ (fun t x => Bridge.toCoreIdx "type index" t = .ok x) P.functions xs) :
    Core.FuncSec (sectBytes (!P.functions.isEmpty) 3 (funcContent P)) xs :=
  section_of (by rw [forall₂_isEmpty h]) (vec_of_forall₂ (fun _ _ hx => index_of hx) h hf.functions_len)
    hf.func_sec

theorem byteArray_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r hlt ih =>
    have hi : i < b.data.toList.length := by simpa using hlt
    rw [ih, List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, getElem!_pos, hlt]
  | case2 i r hlt =>
    have hle : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt hlt
    simp [List.drop_eq_nil_of_le hle]

theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, byteArray_toList_loop]

theorem name_of {s : String} (h : s.toUTF8.size < 2 ^ 32) :
    Name (uleb s.toUTF8.size ++ s.toUTF8.toList) s := by
  have hs : s.toUTF8.size = s.toUTF8.data.toList.length := (Array.length_toList).symm
  have h4 : Silmaril.Wasm.Binaryen.Exe.encU32 s.toUTF8.data.toList.length =
      .ok (Silmaril.Wasm.Binaryen.Exe.encU s.toUTF8.data.toList.length) := by
    unfold Silmaril.Wasm.Binaryen.Exe.encU32
    split
    · rfl
    · rename_i hn; exact absurd (hs ▸ h) hn
  rw [byteArray_toList, hs, Silmaril.Wasm.Wax.Full.Bridge.uleb_eq_encU]
  apply Silmaril.Wasm.Binaryen.Exe.encName_sound
  unfold Silmaril.Wasm.Binaryen.Exe.encName
  rw [h4]; rfl

theorem export_shell {e : Target.Export} {ce : Silmaril.Wasm.Export} (hk : e.kind = .func)
    (hn : e.name.toUTF8.size < 2 ^ 32) (hi : e.index < 2 ^ 32) (h : Bridge.toCoreExport e = .ok ce) :
    Core.Export (exportBytes e) ce := by
  simp only [Bridge.toCoreExport, hk, Bridge.toCoreIdx, hi, dite_true, bind, Except.bind] at h
  cases h
  have := Core.Export.mk (name_of hn) (Core.ExternIdx.func (x := ⟨⟨e.index, hi⟩⟩) (sleb_U32 hi))
  have hb : exportBytes e = (uleb e.name.toUTF8.size ++ e.name.toUTF8.toList) ++ ([0x00] ++ sleb e.index) := by
    simp [exportBytes]
  rw [hb]; exact this

theorem exportSec_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {exs : List Silmaril.Wasm.Export} (h : Bridge.mapRes Bridge.toCoreExport P.exports = .ok exs) :
    Core.ExportSec (sectBytes (!P.exports.isEmpty) 7 (exportContent P)) exs := by
  have h2 := forall₂_and_mem (Q := fun e => e ∈ P.exports) (mapRes_forall₂ h) fun _ h => h
  refine section_of (by rw [forall₂_isEmpty h2]) ?_ hf.export_sec
  exact vec_of_forall₂
    (fun e _ he => export_shell (hs.exports e he.1) (hf.names e he.1) (hf.export_idx e he.1) he.2) h2
    hf.exports_len

/-! ### Code -/

/-- A numeric value type's Core value type (an arbitrary one elsewhere). -/
def coreOf (v : BValType) : Silmaril.Wasm.ValType :=
  match Bridge.toCoreVal v with
  | .ok c => c
  | .error _ => .num (.int .i32)

theorem mapRes_coreOf : ∀ {ls : List BValType}, (∀ v ∈ ls, numVal v = true) →
    Bridge.mapRes Bridge.toCoreVal ls = .ok (ls.map coreOf)
  | [], _ => rfl
  | v :: ls, hn => by
    obtain ⟨cv, hcv, _⟩ := numVal_core (hn v List.mem_cons_self)
    have ih := mapRes_coreOf (ls := ls) fun w hw => hn w (List.mem_cons_of_mem _ hw)
    simp [Bridge.mapRes, hcv, ih, coreOf, bind, Except.bind]

theorem coalesce_expand : ∀ ls : List BValType,
    (coalesceLocals ls).flatMap (fun r => List.replicate r.1 r.2) = ls
  | [] => rfl
  | t :: ts => by
    have ih := coalesce_expand ts
    unfold coalesceLocals
    split
    · rename_i n t' rest heq
      rw [heq] at ih
      split
      · rename_i hb
        have ht : t = t' := by simpa using hb
        subst ht
        rw [← ih]; simp [List.replicate_succ]
      · rw [← ih]; simp
    · rename_i heq
      rw [heq] at ih
      rw [← ih]; simp

theorem flatten_runs (rs : List (Nat × BValType)) :
    (rs.map fun r => List.replicate r.1 (coreOf r.2)).flatten =
      (rs.flatMap fun r => List.replicate r.1 r.2).map coreOf := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih, List.map_replicate]

theorem flatten_lss (ls : List BValType) :
    ((coalesceLocals ls).map fun r => List.replicate r.1 (coreOf r.2)).flatten = ls.map coreOf := by
  rw [flatten_runs, coalesce_expand]

theorem localsVec {ls : List BValType} (hn : ∀ v ∈ ls, numVal v = true) (hl : ls.length < 2 ^ 32) :
    Vec (Core.Locals Core.Forms.all) (localsBytes ls)
      ((coalesceLocals ls).map fun r => List.replicate r.1 (coreOf r.2)) := by
  refine vec_of_map (fun r hm => ?_) (Nat.lt_of_le_of_lt (coalesce_length_le ls) hl)
  obtain ⟨hle, hmem⟩ := coalesce_le ls r hm
  obtain ⟨cv, hcv, henc⟩ := numVal_core (hn _ hmem)
  have hc : coreOf r.2 = cv := by simp [coreOf, hcv]
  rw [hc]
  exact Core.Locals.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 (by omega))
    (Silmaril.Wasm.Binaryen.Exe.encValType_sound henc)

theorem code_entry {ls : List BValType} {bb : List UInt8} {e : Silmaril.Wasm.Expr}
    (hn : ∀ v ∈ ls, numVal v = true) (hl : ls.length < 2 ^ 32)
    (hb : (funcBytes ls bb).length < 2 ^ 32) (he : Core.Expr Core.Forms.all bb e) :
    Core.Code Core.Forms.all (entryBytes ls bb) (ls.map coreOf, e) := by
  have hF := Core.Func.mk (localsVec hn hl) he (by rw [flatten_lss, List.length_map]; exact hl)
  rw [flatten_lss] at hF
  exact Core.Code.mk (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hb) rfl hF

theorem codes_seq {cs : List Target.Code} {codes : List (List Silmaril.Wasm.ValType × Silmaril.Wasm.Expr)}
    (h1 : List.Forall₂ (fun c cd => Bridge.mapRes Bridge.toCoreVal c.locals = .ok cd.1 ∧
      Bridge.toCoreInstrs c.body = .ok cd.2) cs codes) :
    ∀ {bbs : List (List UInt8)},
    List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e → Core.Expr Core.Forms.all bb e) cs bbs →
    (∀ c ∈ cs, (∀ v ∈ c.locals, numVal v = true) ∧ c.locals.length < 2 ^ 32) →
    (∀ p ∈ cs.zip bbs, (funcBytes p.1.locals p.2).length < 2 ^ 32) →
    Seq (Core.Code Core.Forms.all) (List.zipWith (fun c bb => entryBytes c.locals bb) cs bbs).flatten codes := by
  induction h1 with
  | nil => intro bbs h2 _ _; cases h2; exact Seq.nil
  | @cons c cd cs codes hcd _ ih =>
    intro bbs h2 hc hz
    cases h2 with
    | @cons _ bb _ bbs hb tb =>
      obtain ⟨hn, hl⟩ := hc c List.mem_cons_self
      rcases cd with ⟨ls', e'⟩
      obtain ⟨h1, h2⟩ := hcd
      rw [mapRes_coreOf hn] at h1
      cases h1
      have := Seq.cons (code_entry hn hl (hz (c, bb) List.mem_cons_self) (hb _ h2))
        (ih tb (fun c' h => hc c' (List.mem_cons_of_mem _ h)) (fun p hp => hz p (List.mem_cons_of_mem _ hp)))
      simpa using this

theorem codeSec_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {codes : List (List Silmaril.Wasm.ValType × Silmaril.Wasm.Expr)}
    (h1 : List.Forall₂ (fun c cd => Bridge.mapRes Bridge.toCoreVal c.locals = .ok cd.1 ∧
      Bridge.toCoreInstrs c.body = .ok cd.2) P.code codes)
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e → Core.Expr Core.Forms.all bb e)
      P.code bbs) :
    Core.CodeSec Core.Forms.all (sectBytes (!P.code.isEmpty) 10 (codeContent P bbs)) codes := by
  refine section_of (by rw [forall₂_isEmpty h1]) ?_ hf.code_sec
  have hu : U32 (uleb P.code.length) codes.length := by
    rw [← h1.length_eq]; exact Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hf.code_len
  exact Vec.mk hu (codes_seq h1 hb (fun c hc => ⟨hs.locals c hc, hf.locals c hc⟩) hf.bodies)

/-! ### The bridge on a shell -/

theorem toCoreFuncs_inv : ∀ {ts : List Nat} {cs : List Target.Code} {fs : List Silmaril.Wasm.Func},
    Bridge.toCoreFuncs ts cs = .ok fs → ∃ xs codes,
      List.Forall₂ (fun t x => Bridge.toCoreIdx "type index" t = .ok x) ts xs ∧
      List.Forall₂ (fun c cd => Bridge.mapRes Bridge.toCoreVal c.locals = .ok cd.1 ∧
        Bridge.toCoreInstrs c.body = .ok cd.2) cs codes ∧
      xs.length = codes.length ∧ fs = Core.zipFuncs xs codes
  | [], [], fs, h => by cases h; exact ⟨[], [], .nil, .nil, rfl, rfl⟩
  | [], _ :: _, _, h => by simp [Bridge.toCoreFuncs] at h
  | _ :: _, [], _, h => by simp [Bridge.toCoreFuncs] at h
  | t :: ts, c :: cs, fs, h => by
    simp only [Bridge.toCoreFuncs, bind, Except.bind] at h
    split at h
    · cases h
    rename_i x hx
    split at h
    · cases h
    rename_i ls hls
    split at h
    · cases h
    rename_i b hb
    split at h
    · cases h
    rename_i r hr
    cases h
    obtain ⟨xs, codes, h1, h2, hl, rfl⟩ := toCoreFuncs_inv hr
    exact ⟨x :: xs, (ls, b) :: codes, .cons hx h1, .cons ⟨hls, hb⟩ h2, by simp [hl], rfl⟩

end Sections


section Assembly

open Silmaril.Wasm.Binary

theorem toCoreModule_shell {P : Target.Module} (hs : Shell P) {m : Silmaril.Wasm.Module}
    {L : Bridge.Layout} (h : Bridge.toCoreModule P = .ok (m, L)) :
    ∃ tys fs exs, Bridge.mapRes Bridge.toCoreRec P.types = .ok tys ∧
      Bridge.toCoreFuncs P.functions P.code = .ok fs ∧
      Bridge.mapRes Bridge.toCoreExport P.exports = .ok exs ∧
      m = { types := tys, funcs := fs, exports := exs } := by
  simp only [Bridge.toCoreModule, hs.imports, hs.tables, hs.memories, hs.tags, hs.globals, hs.start,
    hs.elem, hs.data, Bridge.mapRes, Bridge.toCoreTables, Bridge.optRes, bind, Except.bind] at h
  cases ht : Bridge.mapRes Bridge.toCoreRec P.types with
  | error => simp [ht] at h
  | ok tys =>
    cases hf : Bridge.toCoreFuncs P.functions P.code with
    | error => simp [ht, hf] at h
    | ok fs =>
      cases he : Bridge.mapRes Bridge.toCoreExport P.exports with
      | error => simp [ht, hf, he] at h
      | ok exs =>
        simp [ht, hf, he] at h
        exact ⟨tys, fs, exs, rfl, rfl, rfl, h.1.symm⟩

theorem zipFuncs_dataIdxs : ∀ {xs : List Silmaril.Wasm.TypeIdx}
    {codes : List (List Silmaril.Wasm.ValType × Silmaril.Wasm.Expr)}, xs.length = codes.length →
    (∀ f ∈ Core.zipFuncs xs codes, Core.Expr.dataIdxs f.body = []) → Core.codesDataIdxs codes = []
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, c :: cs, h, hd => by
    have h0 := hd ⟨x, c.1, c.2⟩ (by simp [Core.zipFuncs])
    have ih := zipFuncs_dataIdxs (xs := xs) (codes := cs) (by simpa using h)
      (fun f hf => hd f (by simp only [Core.zipFuncs, List.zipWith_cons_cons] at hf ⊢
                            exact List.mem_cons_of_mem _ hf))
    simp only [Core.codesDataIdxs, List.flatMap_cons] at ih ⊢
    rw [h0, ih]; rfl

theorem encSection_zero {n : UInt8} {body : List UInt8} :
    Silmaril.Wasm.Binaryen.Exe.encSection n 0 body = .ok [] := by
  unfold Silmaril.Wasm.Binaryen.Exe.encSection; simp; rfl

theorem empty_section {α : Type} {G : Bytes → List α → Prop} {n : UInt8} : Section n G [] [] :=
  Silmaril.Wasm.Binaryen.Exe.encSection_sound (count := 0) (body := []) (fun h => (h rfl).elim)
    (fun _ => rfl) encSection_zero

theorem zipFuncs_locals {cs : List Target.Code}
    {codes : List (List Silmaril.Wasm.ValType × Silmaril.Wasm.Expr)}
    (h2 : List.Forall₂ (fun c cd => Bridge.mapRes Bridge.toCoreVal c.locals = .ok cd.1 ∧
      Bridge.toCoreInstrs c.body = .ok cd.2) cs codes)
    (hn : ∀ c ∈ cs, ∀ v ∈ c.locals, numVal v = true)
    (hmax : ∀ c ∈ cs, c.locals.length ≤ Core.Decode.maxLocals) :
    ∀ {xs : List Silmaril.Wasm.TypeIdx}, ∀ f ∈ Core.zipFuncs xs codes,
      f.locals.length ≤ Core.Decode.maxLocals := by
  induction h2 with
  | nil => intro xs f hf; cases xs <;> simp [Core.zipFuncs] at hf
  | @cons c cd cs codes hcd _ ih =>
    intro xs f hf
    cases xs with
    | nil => simp [Core.zipFuncs] at hf
    | cons x xs =>
      simp only [Core.zipFuncs, List.zipWith_cons_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · have h1 := hcd.1
        rw [mapRes_coreOf (hn c List.mem_cons_self)] at h1
        have h1' := (Except.ok.inj h1).symm
        show cd.1.length ≤ _
        rw [h1', List.length_map]
        exact hmax c List.mem_cons_self
      · exact ih (fun c' h => hn c' (List.mem_cons_of_mem _ h))
          (fun c' h => hmax c' (List.mem_cons_of_mem _ h)) f hf

/-- The shell in the Core grammar, followed by custom sections `cs`. -/
theorem shell_encodes_with {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = []) {cs : Bytes} (hc : Customs cs) :
    Core.Encodes (shellBytes P bbs ++ cs) m := by
  obtain ⟨tys, fs, exs, ht, hfs, he, rfl⟩ := toCoreModule_shell hs hm
  obtain ⟨xs, codes, h1, h2, hl, rfl⟩ := toCoreFuncs_inv hfs
  have hTy := typeSec_shell hs hf ht
  have hFn := funcSec_shell hf h1
  have hEx := exportSec_shell hs hf he
  have hCo := codeSec_shell hs hf h2 hb
  have hM := Core.Module.mk (F := Core.Forms.all) Customs.nil hTy Customs.nil
    (empty_section (G := Vec (Core.Import Core.Forms.all))) Customs.nil hFn
    Customs.nil (empty_section (G := Vec (Core.Table Core.Forms.all))) Customs.nil
    (empty_section (G := Vec (Core.Mem Core.Forms.all))) Customs.nil Core.TagSec.absent
    Customs.nil (empty_section (G := Vec (Core.Global Core.Forms.all))) Customs.nil hEx
    Customs.nil (Silmaril.Wasm.Binaryen.Exe.startSec_sound (st := none) encSection_zero)
    Customs.nil (empty_section (G := Vec (Core.Elem Core.Forms.all))) Customs.nil
    Core.DataCntSec.absent Customs.nil hCo Customs.nil
    (empty_section (G := Vec (Core.Data Core.Forms.all))) hc
    (fun n hn => by cases hn) (Or.inr (zipFuncs_dataIdxs hl hd)) hl
  convert hM using 1
  simp [shellBytes, magic, version]

/-- **The shell in the Core grammar.** -/
theorem shell_encodes {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = []) :
    Core.Encodes (shellBytes P bbs) m := by
  simpa using shell_encodes_with hs hf hm hb hd Customs.nil

/-- The certified Core decoder reads the shell back as exactly `m`. -/
theorem decode_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals) :
    Core.Decode.decodeModule ⟨(shellBytes P bbs).toArray⟩ = .ok m := by
  refine Core.Decode.decodeModule_complete (shell_encodes hs hf hm hb hd) ?_
  obtain ⟨tys, fs, exs, -, hfs, -, rfl⟩ := toCoreModule_shell hs hm
  obtain ⟨xs, codes, -, h2, -, rfl⟩ := toCoreFuncs_inv hfs
  intro f hf'
  exact zipFuncs_locals h2 hs.locals hmax f hf'

/-- **Writer to decoder.** The production writer's bytes for a shell payload decode to `m`. -/
theorem decode_moduleBytes_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P)
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {m : Silmaril.Wasm.Module} {L : Bridge.Layout}
    (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals) {b : ByteArray}
    (hw : Binary.moduleBytes P = .ok b) :
    Core.Decode.decodeModule b = .ok m := by
  rw [moduleBytes_shell hs he hh hf] at hw
  cases hw
  exact decode_shell hs hf hm hb hd hmax

/-! ## Direct name maps -/

theorem dup_false {α : Type} : ∀ {l : List (Nat × α)}, l.Pairwise (fun a b => a.1 < b.1) →
    Binary.sortedNames.dup l = false
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: r, h => by
    have hab : a.1 < b.1 := List.rel_of_pairwise_cons h List.mem_cons_self
    have ih := dup_false (List.Pairwise.of_cons h)
    simp only [Binary.sortedNames.dup, ih, Bool.or_false]
    simpa using Nat.ne_of_lt hab

/-- A map with strictly increasing indices passes the writer's sort unchanged. -/
theorem sortedNames_of_lt {α : Type} {l : List (Nat × α)} (h : l.Pairwise (fun a b => a.1 < b.1)) :
    Binary.sortedNames l = pure l := by
  have hs : l.mergeSort (fun a b => decide (a.1 ≤ b.1)) = l :=
    List.mergeSort_of_pairwise (h.imp fun hab => by simp; omega)
  unfold Binary.sortedNames
  simp only [hs, dup_false h, Bool.false_eq_true, ↓reduceIte]

theorem emits_sub_then {e : Enc Unit} {c : List UInt8} (h : Emits e c) {k : Out → Enc Unit}
    {bk : List UInt8} (hk : Emits (k { bytes := c.toArray }) bk) : Emits (do let o ← sub e; k o) bk := by
  intro s
  rw [StateT.run_bind, sub_run (run_of_emits h) s]
  exact hk s

theorem emits_nameVec {l : List (Nat × String)} (h : NameMapOk l) :
    Emits (vec (fun (i, n) => do u32 i; name n) l) (nameMapBytes l) := by
  refine emits_vec h.len fun p hp => ?_
  obtain ⟨i, n⟩ := p
  show Emits (do u32 i; name n) (uleb i ++ uleb n.toUTF8.size ++ n.toUTF8.toList)
  rw [List.append_assoc]
  exact emits_bind (emits_u32 _ (h.entries _ hp).1) (emits_name (h.entries _ hp).2)

theorem emits_nameSubsection {id : Nat} {l : List (Nat × String)} (h : NameMapOk l) :
    Emits (nameSubsection id l) (nameSubBytes id.toUInt8 l) := by
  have hv := emits_nameVec h
  unfold nameSubsection nameSubBytes
  apply emits_unless
  rw [sortedNames_of_lt h.sorted, pure_bind]
  refine emits_sub_then hv ?_
  simp only [List.size_toArray]
  rw [List.append_assoc]
  exact emits_bind (emits_byte id) (emits_bind (emits_u32 _ h.size) (emits_bytes _))

theorem emits_indirect_nil (id : Nat) : Emits (indirectNameSubsection id []) [] := by
  unfold indirectNameSubsection; simpa using emits_pure

/-- The `name` content of names with only direct maps. -/
theorem emits_nameBody_direct {n : Names} {labels : Bool} (hm : n.module = none) (hloc : n.locals = [])
    (hlab : n.labels = []) (hfld : n.fields = [])
    (hok : ∀ l ∈ [n.functions, n.types, n.tables, n.memories, n.globals, n.elem, n.data, n.tags],
      NameMapOk l) :
    Emits (nameBody n labels) (directNameBytes n) := by
  rcases n with ⟨module, functions, locals, labels', types, fields, tags, globals, tables, memories,
    data, elem⟩
  simp only at hm hloc hlab hfld hok
  subst hm hloc hlab hfld
  have ok := fun l (h : l ∈ [functions, types, tables, memories, globals, elem, data, tags]) => hok l h
  have tl := emits_bind (emits_nameSubsection (id := 0x04) (ok types (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x05) (ok tables (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x06) (ok memories (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x07) (ok globals (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x08) (ok elem (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x09) (ok data (by simp)))
    (emits_bind (emits_indirect_nil 0x0A)
      (emits_nameSubsection (id := 0x0B) (ok tags (by simp)))))))))
  have hd := emits_bind (emits_nameSubsection (id := 0x01) (ok functions (by simp)))
    (emits_bind (emits_indirect_nil 0x02) tl)
  have hd' := emits_bind (emits_nameSubsection (id := 0x01) (ok functions (by simp)))
    (emits_bind (emits_indirect_nil 0x02) (emits_bind (emits_indirect_nil 0x03) tl))
  unfold nameBody
  cases labels
  · convert hd using 1 <;>
      first | rfl | (unfold directNameBytes; simp only [List.append_assoc, List.nil_append]; rfl)
  · convert hd' using 1 <;>
      first | rfl | (unfold directNameBytes; simp only [List.append_assoc, List.nil_append]; rfl)

/-! ## Indirect name maps -/

theorem emits_indirectSubsection {id : Nat} {l : List (Nat × List (Nat × String))}
    (h : IndirectMapOk l) :
    Emits (indirectNameSubsection id l) (indirectSubBytes id.toUInt8 l) := by
  have hv : Emits (vec (fun (i, inner) => do
      u32 i; vec (fun (j, n) => do u32 j; name n) (← sortedNames inner)) l) (indirectMapBytes l) := by
    refine emits_vec h.len fun p hp => ?_
    obtain ⟨i, inner⟩ := p
    obtain ⟨hi, hin⟩ := h.entries _ hp
    show Emits (do u32 i; vec (fun (j, n) => do u32 j; name n) (← sortedNames inner))
      (uleb i ++ nameMapBytes inner)
    rw [sortedNames_of_lt hin.sorted]
    exact emits_bind (emits_u32 _ hi) (by simpa using emits_nameVec hin)
  unfold indirectNameSubsection indirectSubBytes
  apply emits_unless
  rw [sortedNames_of_lt h.sorted, pure_bind]
  refine emits_sub_then hv ?_
  simp only [List.size_toArray]
  rw [List.append_assoc]
  exact emits_bind (emits_byte id) (emits_bind (emits_u32 _ h.size) (emits_bytes _))

/-- The `name` content of names without a module name. -/
theorem emits_nameBody {n : Names} {labels : Bool} (hm : n.module = none) (h : NamesOk n) :
    Emits (nameBody n labels) (nameContentBytes n labels) := by
  rcases n with ⟨module, functions, locals, labels', types, fields, tags, globals, tables, memories,
    data, elem⟩
  simp only at hm
  subst hm
  have d := fun l (hl : l ∈ [functions, types, tables, memories, globals, elem, data, tags]) =>
    h.direct l hl
  have ind := fun l (hl : l ∈ [locals, labels', fields]) => h.indirect l hl
  have tl := emits_bind (emits_nameSubsection (id := 0x04) (d types (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x05) (d tables (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x06) (d memories (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x07) (d globals (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x08) (d elem (by simp)))
    (emits_bind (emits_nameSubsection (id := 0x09) (d data (by simp)))
    (emits_bind (emits_indirectSubsection (id := 0x0A) (ind fields (by simp)))
      (emits_nameSubsection (id := 0x0B) (d tags (by simp)))))))))
  have hf := emits_nameSubsection (id := 0x01) (d functions (by simp))
  have hl := emits_indirectSubsection (id := 0x02) (ind locals (by simp))
  unfold nameBody
  cases labels
  · have hd := emits_bind hf (emits_bind hl tl)
    convert hd using 1 <;>
      first | rfl | (unfold nameContentBytes; simp only [List.append_assoc, List.nil_append,
        Bool.false_eq_true, ↓reduceIte]; rfl)
  · have hd := emits_bind hf (emits_bind hl
      (emits_bind (emits_indirectSubsection (id := 0x03) (ind labels' (by simp))) tl))
    convert hd using 1 <;>
      first | rfl | (unfold nameContentBytes; simp only [List.append_assoc, ↓reduceIte]; rfl)

/-! ## The named frame in the Core grammar -/

/-- The `name` section is a custom section: Core's `Customs` accepts it whatever its content. -/
theorem customs_nameSec {c : List UInt8} (hl : c.length + 5 < 2 ^ 32) : Customs (nameSecBytes c) := by
  cases c with
  | nil => exact Customs.nil
  | cons x xs =>
    have hN : Name [4, 110, 97, 109, 101] "name" := by
      rw [← name_name_bytes]; exact name_of (by rw [name_size]; decide)
    have hC := Custom.mk (x :: xs) hN
    have hlen : ([4, 110, 97, 109, 101] ++ (x :: xs)).length = (x :: xs).length + 5 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hS := Section.mk (N := 0) (Silmaril.Wasm.Wax.Full.Bridge.uleb_U32 hl) hlen.symm hC
    have h := Customs.cons ⟨_, hS⟩ Customs.nil
    simpa [nameSecBytes] using h

theorem named_encodes {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P) (hf : Fits P bbs)
    {m : Silmaril.Wasm.Module} {L : Bridge.Layout} (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = []) {c : List UInt8}
    (hl : c.length + 5 < 2 ^ 32) :
    Core.Encodes (shellBytes P bbs ++ nameSecBytes c) m :=
  shell_encodes_with hs hf hm hb hd (customs_nameSec hl)

/-- **Named writer to decoder.** The writer's bytes with a `name` section decode to `m`. -/
theorem decode_outputBytes_named_shell {P : Target.Module} {bbs : List (List UInt8)} (hs : Shell P)
    (he : List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) P.code bbs)
    (hh : ∀ c ∈ P.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body)
    (hf : Fits P bbs) {m : Silmaril.Wasm.Module} {L : Bridge.Layout}
    (hm : Bridge.toCoreModule P = .ok (m, L))
    (hb : List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
      Core.Expr Core.Forms.all bb e) P.code bbs)
    (hd : ∀ f ∈ m.funcs, Core.Expr.dataIdxs f.body = [])
    (hmax : ∀ c ∈ P.code, c.locals.length ≤ Core.Decode.maxLocals)
    {N : Names} {labels : Bool} {c : List UInt8} (hn : Emits (nameBody N labels) c)
    (hl : c.length + 5 < 2 ^ 32) {b : ByteArray}
    (hw : Binary.outputBytes { payload := P, metadata := { names := N }, encoding := { labelNames := labels } } = .ok b) :
    Core.Decode.decodeModule b = .ok m := by
  rw [outputBytes_named_shell hs he hh hf (emits_nameSection hn hl)] at hw
  cases hw
  refine Core.Decode.decodeModule_complete (named_encodes hs hf hm hb hd hl) ?_
  obtain ⟨tys, fs, exs, -, hfs, -, rfl⟩ := toCoreModule_shell hs hm
  obtain ⟨xs, codes, -, h2, -, rfl⟩ := toCoreFuncs_inv hfs
  exact zipFuncs_locals h2 hs.locals hmax

end Assembly

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.MultiFnFrame

module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Module
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Join
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.JoinNorm
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrAll
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Hints
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Bodies
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Sections
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleRoundtrip
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Metadata
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleMetadata
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.EmptyHints
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.HintTable

public section

/-! # Readback laws: decoder ∘ writer, section payloads in dependency order

Each law says: within the stated `Fits` bounds, the writer's encoder (`Binary.*`, as
`Binary.output` uses it) succeeds and appends some bytes `bs` (`Emits`), and the
decoder's reader (`Decode.*`, as `decodeModule` uses it) reads exactly `bs` back
(`Reads`) as the input, up to the `Norm.*` erasure of names. The laws are stated in
dependency order:

1. **Types:** heap, reference, value, storage, field, global and table types, limits,
   subtypes, recursion groups, and the type section.
2. **Imports:** descriptions, written entries (single, `0x7F` and `0x7E` groups), and
   the import section, with the group normal form `Norm.importGroup`.
3. **Declarations:** the function, table (without initializers), memory, tag, export
   and start sections.
4. **Code:** the locals vector, through the writer's run coalescing.
5. **Hint join:** detaching the `hinted` nodes that `Target.attachHints` puts on a
   hint-free body gives the body and the (sorted) hints back.

6. **Instructions**: every hint-free instruction the writer accepts (`Fits.instr`, the
   writer's acceptance conditions plus the reader's `memarg` exponent bound), at any
   nesting depth, including `try_table` and legacy `try`. Writer bytes start with a
   non-terminator and are read back by `instr` (with fuel above three times their
   length) and, as an expression, by `expr` and `exprOf` without a hint table.
   With the writer's own hint table, `exprOf` rebuilds the `hinted` nodes that
   `attachHints` puts on such a body (offset → hint-node recovery), and detaching them
   gives the body and the sorted hints back.

7. **Expression-bearing section entries**: tables with initializers, globals, element
   segments in each of the writer's encodings, data segments, and hint-free function
   bodies.

**Whole modules** (`decodeModule_outputBytes_meta`): the writer's bytes for an output
without code metadata, with any names, target features and import grouping (groups nonempty,
not past the imports), decode back to the payload, `Norm.metadata` and `Norm.encoding`, with
no flags. `decodeModule_outputBytes_code` admits code metadata: distinct functions, distinct
ordinals per function, hints that fit (`Fits.hints`), and `u32` priorities. The decoded
metadata is still `Norm.metadata`, whose code part is `Norm.code`. Empty hint records are
allowed: the writer gives the same bytes without them (`outputBytes_dropEmptyHints`), and
`Norm.code` drops them (`norm_metadata_dropEmptyHints`).

**Code metadata** (at the end): the writer's `metadata.code.*` section contents are read
back by `hintSection`, each section's `HintTable.read` step is `codeHintStep`, and the
decoder's code-metadata loop (`readHintSections`) on the writer's sections gives a table
that agrees with the writer's hints offset by offset (`hintsAt`), with its priorities, and
with no flags.

See `docs/projects/wasm/wasm-wax-full-decode.md` for what the tests (`Decode.Tests`,
`Decode.Module.Tests`, the corpora, the resolver goldens of `Wat.ModuleTests`) check beyond
these laws.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Target
open Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode in
section

/-! ## Types -/

theorem rb_heapType (h : Target.HeapType Nat) (hf : Fits.heapType h) :
    ∃ bs, Emits (Binary.heapType h) bs ∧ Reads heapType bs h :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_heapType h hf

theorem rb_refType (r : Target.RefType Nat) (hf : Fits.refType r) :
    ∃ bs, Emits (Binary.refType r) bs ∧ Reads refType bs r :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_refType r hf

theorem rb_valType (v : BValType) (hf : Fits.valType v) :
    ∃ bs, Emits (Binary.valType v) bs ∧ Reads valType bs v :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_valType v hf

theorem rb_storageType (t : BStorageType) (hf : Fits.storageType t) :
    ∃ bs, Emits (Binary.storageType t) bs ∧ Reads storageType bs t :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_storageType t hf

theorem rb_fieldType (f : BFieldType) (hf : Fits.fieldType f) :
    ∃ bs, Emits (Binary.fieldType f) bs ∧ Reads fieldType bs f :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_fieldType f hf

theorem rb_globalType (g : BGlobalType) (hf : Fits.globalType g) :
    ∃ bs, Emits (Binary.globalType g) bs ∧ Reads globalType bs g :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_globalType g hf

theorem rb_limits (memory : Bool) (l : Target.Limits) (hf : Fits.limits memory l) :
    ∃ bs, Emits (Binary.limits l) bs ∧ Reads (limits memory) bs l :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_limits memory l hf

theorem rb_tableType (t : Target.TableType Nat) (hf : Fits.tableType t) :
    ∃ bs, Emits (Binary.tableType t) bs ∧ Reads tableType bs t :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_tableType t hf

theorem rb_subType (t : BSubType) (hf : Fits.subType t) :
    ∃ bs, Emits (Binary.subType t) bs ∧ Reads subType bs (Norm.subType t) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_subType t hf

theorem rb_recType (t : BRecType) (hf : Fits.recType t) :
    ∃ bs, Emits (Binary.recType t) bs ∧ Reads recType bs (Norm.recType t) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_recType t hf

/-- The type section payload. -/
theorem rb_types (ts : List BRecType) (hl : ts.length < 2 ^ 32) (h : ∀ t ∈ ts, Fits.recType t) :
    ∃ bs, Emits (Binary.vec Binary.recType ts) bs ∧
      Reads (vec recType "recursion group") bs (ts.map Norm.recType) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_types ts hl h

/-! ## Imports -/

theorem rb_importDesc (d : Target.ImportDesc) (hf : Fits.importDesc d) :
    ∃ bs, Emits (Binary.importDesc d) bs ∧ Reads importDesc bs d :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_importDesc d hf

theorem rb_importEntry (e : Binary.ImportEntry) (hf : Fits.importEntry e) :
    ∃ bs, Emits (Binary.importEntry e) bs ∧
      Reads importEntry bs (some (entryImports e, Norm.importGroup e), [], []) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_importEntry e hf

/-- The import section payload, as written entries. -/
theorem rb_importSection (es : List Binary.ImportEntry) (hl : es.length < 2 ^ 32)
    (h : ∀ e ∈ es, Fits.importEntry e) :
    ∃ bs, Emits (Binary.vec Binary.importEntry es) bs ∧ Reads (vec importEntry "import") bs
      (es.map fun e => (some (entryImports e, Norm.importGroup e), [], [])) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_importSection es hl h

/-! ## Declarations -/

theorem rb_functions (fs : List Nat) (hl : fs.length < 2 ^ 32) (h : ∀ f ∈ fs, f < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (Binary.sIdx · "type index") fs) bs ∧
      Reads (vec (u32 "type index") "function") bs fs :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_functions fs hl h

theorem rb_table_noInit (t : Target.TableType Nat) (hf : Fits.tableType t) :
    ∃ bs, Emits (Binary.tableType t) bs ∧ Reads table bs { type := t } :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_table_noInit t hf

theorem rb_memories (ms : List Target.Limits) (hl : ms.length < 2 ^ 32)
    (h : ∀ m ∈ ms, Fits.limits true m) :
    ∃ bs, Emits (Binary.vec Binary.limits ms) bs ∧ Reads (vec (limits true) "memory") bs ms :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_memories ms hl h

theorem rb_tags (ts : List Nat) (hl : ts.length < 2 ^ 32) (h : ∀ t ∈ ts, t < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun t => do Binary.byte 0x00; Binary.sIdx t "type index") ts) bs ∧
      Reads (vec tag "tag") bs ts :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_tags ts hl h

theorem rb_exports (es : List Target.Export) (hl : es.length < 2 ^ 32)
    (h : ∀ e ∈ es, e.name.utf8ByteSize < 2 ^ 32 ∧ e.index < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun e => do
        Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
        Binary.sIdx e.index "export index") es) bs ∧
      Reads (vec «export» "export") bs es :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_exports es hl h

theorem rb_start (s : Nat) (h : s < 2 ^ 32) :
    ∃ bs, Emits (Binary.sIdx s "function index") bs ∧ Reads (u32 "function index") bs s :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_start s h

/-! ## Code -/

/-- The locals vector: the writer coalesces runs, the reader expands them and reports
that the runs were maximal. -/
theorem rb_locals (l : List BValType) (hn : l.length ≤ maxLocals) (hf : ∀ v ∈ l, Fits.valType v) :
    ∃ bs, Emits (Binary.vec (fun p => do Binary.u32 p.1 "local count"; Binary.valType p.2)
        (Binary.coalesceLocals l)) bs ∧ Reads locals bs (l, true) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_locals l hn hf

/-! ## Hint join -/

/-- Ordinals → `hinted` nodes → ordinals: detaching what `attachHints` attached to a
hint-free body gives the body and the hints back (sorted by ordinal). -/
theorem detach_attach {hs : List (Nat × Target.Hints Nat)} (hs_s : HintsSorted hs) {b b' : List BInstr}
    (hb : HintFree.list b = true) (h : attachHints hs b = .ok b') : detachHints b' = (b, hs) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.detach_attach hs_s hb h

/-- The body `detachHints` returns is hint-free: decoded payload bodies never carry a
`hinted` node (the bridge's `NonRep.hint` cannot fire on decoder output). -/
theorem detachHints_hintFree (b : List BInstr) : HintFree.list (detachHints b).1 = true :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.detachHints_hintFree b

/-! ## Instructions -/

/-- Instruction readback for every instruction the writer accepts: the writer emits a byte string starting with a
non-terminator, and `instr` reads it back with any fuel above three times its length. -/
theorem rb_instr (i : BInstr) (hf : Fits.instr i) :
    ∃ b bs, Emits (Binary.instr i) (b :: bs) ∧ isTerminator b.toNat = false ∧
      ∀ fuel, 3 * (b :: bs).length < fuel → ReadsN (instr fuel) (b :: bs) i :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_instr_fits i hf

/-- Expression readback (no hint table). -/
theorem rb_expr (e : List BInstr) (hf : Fits.instrs e) :
    ∃ bs, Emits (Binary.expr e) bs ∧ ReadsN expr bs e :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_expr e hf

/-- The writer's bytes for a hint-free expression it accepts decode back to it with
`exprOf` (no hint table). -/
theorem exprOf_expr (e : List BInstr) (hf : Fits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ = .ok e :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.exprOf_expr e hf h

/-! ## Expressions with a hint table -/

/-- An expression of the hinted fragment (`HFits.instrs`: `Fits.instrs` skeletons with at
most one `hinted` wrapper per instruction) decodes from its writer bytes with the writer's
own hint table: `exprOf` rebuilds every `hinted` node and leaves no hint unmatched. -/
theorem exprOf_expr_hints (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ o.hints = .ok e :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.exprOf_expr_hints e hf h

/-- **Readback with any agreeing hint table.** The decoder sees a hint table only through
`hintsAt`. So an expression of the hinted fragment decodes from its writer bytes, at
origin `k`, with every table that holds the same hints at each offset as the writer's
table moved `k` bytes on, whatever its order. `decodeBodies` uses this: it calls
`exprOf` at the locals' length with the `HintTable` it built, and that table is not in
the writer's order. -/
theorem exprOf_expr_hints_agree (e : List BInstr) (hf : HFits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) (k : Nat) {H : Array (Nat × Target.Hints Nat)}
    (hH : ∀ off, hintsAt off H.toList = hintsAt off (o.hints.toList.map fun x => (k + x.1, x.2))) :
    exprOf ⟨o.bytes⟩ H k = .ok e :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.exprOf_expr_hints_agree e hf h k hH

/-- The writer's hint table for a body with hints attached by ordinal lists strictly
increasing offsets, all inside the body's bytes. So its offsets are distinct, which the
decoder's hint sections require (`duplicateHint`). -/
theorem attachHints_hints_sorted {hs : List (Nat × Target.Hints Nat)} {b b' : List BInstr}
    (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) :
    o.hints.toList.Pairwise (fun a b => a.1 < b.1) ∧ ∀ x ∈ o.hints.toList, x.1 < o.bytes.size :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.attachHints_hints_sorted hb h ho

/-- Permuting a hint table with distinct offsets changes no `hintsAt`. -/
theorem hintsAt_perm {L L' : List (Nat × Target.Hints Nat)} (hp : L.Perm L')
    (hd : (L.map (·.1)).Nodup) (off : Nat) : hintsAt off L = hintsAt off L' :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.pick_perm hp hd off

/-- **Offset → hint-node recovery.** Attach hints by ordinal to a hint-free body the writer
accepts and write the hinted body: decoding the bytes with the writer's own hint table
rebuilds the hinted body. -/
theorem exprOf_attachHints {hs : List (Nat × Target.Hints Nat)} {b b' : List BInstr}
    (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ o.hints = .ok b' :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.exprOf_attachHints hb h ho

/-- The round trip of the hint join through the binary format: with hints sorted by
ordinal, the decoded body detaches to the hint-free body and the hints it started from. -/
theorem detach_exprOf_attachHints {hs : List (Nat × Target.Hints Nat)} (hs_s : HintsSorted hs)
    {b b' : List BInstr} (hb : Fits.instrs b) (h : attachHints hs b = .ok b') {o : Out}
    (ho : (Binary.expr b').run {} = .ok ((), o)) :
    ∃ d, exprOf ⟨o.bytes⟩ o.hints = .ok d ∧ detachHints d = (b, hs) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.detach_exprOf_attachHints hs_s hb h ho

/-- Hints with distinct ordinals attach as their sorted form `sortByIdx` does: `attachHints`
sees them only through `hintAt` and the multiset of ordinals. -/
theorem attachHints_sortByIdx {hs : List (Nat × Target.Hints Nat)} (hd : (hs.map (·.1)).Nodup)
    (b : List BInstr) : attachHints hs b = attachHints (sortByIdx hs) b :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.attachHints_sortByIdx hd b

/-- **The hint join on unsorted hints.** Attaching hints with distinct ordinals, in any
order, to a hint-free body and detaching them gives the body and the hints sorted by
ordinal: the order `Norm.code` uses. -/
theorem detach_attach_sortByIdx {hs : List (Nat × Target.Hints Nat)} (hd : (hs.map (·.1)).Nodup)
    {b b' : List BInstr} (hb : HintFree.list b = true) (h : attachHints hs b = .ok b') :
    detachHints b' = (b, sortByIdx hs) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.detach_attach_sortByIdx hd hb h

/-- **A hinted function body through the writer.** For a body with hints attached by
ordinal, the writer's `codeBody` output has locals that read back and a hint table
(offsets from the start of the body) with strictly increasing offsets. Its expression
reads back, from the end of the locals, with any table that has the same `hintsAt` at
every offset. `decodeBodies` calls the decoder in exactly this way. -/
theorem rb_codeBody_hints (c : Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) (hb : Fits.instrs c.body)
    {hs : List (Nat × Target.Hints Nat)} {b' : List BInstr} (ha : attachHints hs c.body = .ok b') :
    ∃ (o : Out) (u : Nat), (∀ s, (Binary.codeBody { c with body := b' }).run s = .ok (o, s)) ∧
      (∀ off, decodeBodies.runLocals off ⟨o.bytes⟩ = .ok ((c.locals, true), u)) ∧
      o.hints.toList.Pairwise (fun a b => a.1 < b.1) ∧ (∀ x ∈ o.hints.toList, x.1 < o.bytes.size) ∧
      ∀ H : Array (Nat × Target.Hints Nat), (∀ off, hintsAt off H.toList = hintsAt off o.hints.toList) →
        exprOf ((⟨o.bytes⟩ : ByteArray).extract u o.bytes.size) H u = .ok b' :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_codeBody_hints c hn hl hb ha

/-! ## Expression-bearing section entries -/

/-- A table entry, as the table section of `Binary.output` writes it. -/
theorem rb_table (t : Target.Table) (hf : Fits.table t) :
    ∃ bs, Emits (match t.init with
      | some e => do Binary.byte 0x40; Binary.byte 0x00; Binary.tableType t.type; Binary.expr e
      | none => Binary.tableType t.type) bs ∧ ReadsN table bs t :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_table t hf

theorem rb_global (g : Target.Global) (ht : Fits.globalType g.type) (he : Fits.instrs g.init) :
    ∃ bs, Emits (do Binary.globalType g.type; Binary.expr g.init) bs ∧ ReadsN global bs g :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_global g ht he

/-- An element segment, in whichever encoding the writer chooses; the decoder reports no
normalization for it. -/
theorem rb_elem (e : Target.Elem) (hf : Fits.elem e) :
    ∃ bs, Emits (Binary.elemSegment e) bs ∧ ReadsN elem bs (e, []) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_elem e hf

theorem rb_data (d : Target.Data) (hf : Fits.data d) :
    ∃ bs, Emits (Binary.dataSegment d) bs ∧ ReadsN data bs (d, []) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_data d hf

/-- A function body without hints: the writer's `codeBody` bytes give back the locals (in
maximal runs) and the body, through the two calls `decodeBodies` makes. -/
theorem rb_codeBody (c : Target.Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) (hb : Fits.instrs c.body) :
    ∃ (o : Out) (u : Nat), (∀ s, (Binary.codeBody c).run s = .ok (o, s)) ∧
      (∀ off, decodeBodies.runLocals off ⟨o.bytes⟩ = .ok ((c.locals, true), u)) ∧
      ∀ origin, exprOf ((⟨o.bytes⟩ : ByteArray).extract u o.bytes.size) #[] origin = .ok c.body :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_codeBody c hn hl hb

/-! ## Whole modules (first scope) -/

/-- **Module readback, without metadata or import groups.** If the writer's bytes for an
output exist, and its payload satisfies `Fits.module`, has no metadata and writes every
import alone, then `decodeModule` reads the bytes back to the same payload (type names
erased), empty metadata, the decoder's default encoding, and no normalization, nothing
outside the shape and no kept-aside sections. -/
theorem decodeModule_outputBytes (o : Target.Output) (hf : Fits.module o.payload)
    (hmd : o.metadata = {}) (hg : o.encoding.importGroups = []) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = {} ∧ d.output.encoding = { importGroups := [], labelNames := true } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.decodeModule_outputBytes o hf hmd hg hb

/-- **Module readback with names, target features and import groups.** If the writer's bytes
for an output exist, its payload satisfies `Fits.module`, it has no code metadata, and its
import groups are nonempty and cover at most the imports, then `decodeModule` reads the bytes
back to the payload (type names erased), the normal metadata (`Norm.metadata`: sorted name
maps, label names as the encoding writes them, the features), the normal encoding
(`Norm.encoding`), and no normalization, nothing outside the shape and no kept-aside
sections. -/
theorem decodeModule_outputBytes_meta (o : Target.Output) (hf : Fits.module o.payload)
    (hmc : o.metadata.code = [])
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.decodeModule_outputBytes_meta o hf hmc hpos hcov hb

/-- **Empty hints do not change the writer's bytes.** If the writer's bytes for an output
exist, its payload satisfies `Fits.module` and each code-metadata entry has distinct
ordinals, then the writer gives the same bytes for the output without its empty hint records
(`dropEmptyHints`). -/
theorem outputBytes_dropEmptyHints (o : Target.Output) (hf : Fits.module o.payload)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup) {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) : Binary.outputBytes (dropEmptyHints o) = .ok b :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.outputBytes_dropEmptyHints o hf hord hb

/-- `Norm.code` drops empty hints, so dropping them first does not change it. -/
theorem norm_code_dropEmptyHints (o : Target.Output) :
    Norm.code (dropEmptyHints o).metadata.code = Norm.code o.metadata.code :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.norm_code_dropEmptyHints o

theorem norm_metadata_dropEmptyHints (o : Target.Output) :
    Norm.metadata (dropEmptyHints o) = Norm.metadata o :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.norm_metadata_dropEmptyHints o

/-- **Module readback with code metadata.** If the writer's bytes for an output exist, its
payload satisfies `Fits.module`, its code metadata names each function at most once, gives
each function distinct ordinals, hints that fit (`Fits.hints`: a frequency is a byte, call
targets fit a `u32`) and `u32` priorities, and its import groups are nonempty and cover at
most the imports, then `decodeModule` reads the bytes back to the payload (type names
erased), the normal metadata (`Norm.metadata`, whose code part is `Norm.code`: per function,
the non-empty hints sorted by ordinal, entries sorted by function, and those with neither
hints nor a priority dropped), the normal encoding, and no normalization, nothing outside the
shape and no kept-aside sections. The writer's success gives the rest: every metadata index
names a body, and every body's hints attach. Empty hint records are allowed: the writer
ignores them (`outputBytes_dropEmptyHints`). -/
theorem decodeModule_outputBytes_code (o : Target.Output) (hf : Fits.module o.payload)
    (hmd : (o.metadata.code.map (·.1)).Nodup)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup)
    (hhint : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, Fits.hints x.2)
    (hpri : ∀ e ∈ o.metadata.code, ∀ p, e.2.priority = some p →
      p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32)
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.decodeModule_outputBytes_code' o hf hmd hord hhint
    hpri hpos hcov hb

end


/-! ## Metadata the writer derives

8. **Import grouping:** a successful `Binary.importEntries gs is` run gives entries that
   flatten back to `is`, whose decoder groups are `Norm.groups` of the groups the writer
   used (`Norm.encoding`'s, without the erasure of an all-single grouping), that satisfy
   `Fits.importEntry`, and that the import-section reader takes back.
9. **`target_features`:** the writer's feature vector is read back.
10. **`name`:** whenever the writer's `name` payload succeeds, `Binary.Names.readNameData`
   reads it with no issues, and `namesOf` gives `Norm.names`. -/

theorem importEntries_flatMap {gs : List Target.ImportGroup} {is : List Target.Import}
    {es : List Binary.ImportEntry} {s s' : Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s')) : es.flatMap entryImports = is :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.importEntries_flatMap h

/-- When the groups are nonempty and cover at most the imports, the decoder's groups of the
written entries are `Norm.groups is.length gs`. -/
theorem importEntries_groups {gs : List Target.ImportGroup} {is : List Target.Import}
    {es : List Binary.ImportEntry} {s s' : Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hpos : ∀ g ∈ gs, groupSize g ≠ 0) (hcov : (gs.map groupSize).sum ≤ is.length) :
    es.map Norm.importGroup = Norm.groups is.length gs :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.importEntries_groups h hpos hcov

theorem importEntries_encoding {gs : List Target.ImportGroup} {is : List Target.Import}
    {es : List Binary.ImportEntry} {s s' : Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hpos : ∀ g ∈ gs, groupSize g ≠ 0) (hcov : (gs.map groupSize).sum ≤ is.length)
    (labels : Bool) :
    (Norm.encoding is.length { importGroups := gs, labelNames := labels }).importGroups =
      if (es.map Norm.importGroup).all (· == .single) then [] else es.map Norm.importGroup :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.importEntries_encoding h hpos hcov labels

/-- Every written entry fits, including the `0x7F` side condition: the writer turns a group
of two or more imports that share one description into `0x7E`. -/
theorem importEntries_fits {gs : List Target.ImportGroup} {is : List Target.Import}
    {es : List Binary.ImportEntry} {s s' : Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) : ∀ e ∈ es, Fits.importEntry e :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.importEntries_fits h hl hf

theorem rb_importEntries {gs : List Target.ImportGroup} {is : List Target.Import}
    {es : List Binary.ImportEntry} {s s' : Out}
    (h : (Binary.importEntries gs is).run s = .ok (es, s'))
    (hl : is.length < 2 ^ 32) (hf : ∀ i ∈ is, ImportFits i) :
    ∃ bs, Emits (Binary.vec Binary.importEntry es) bs ∧
      Reads (vec importEntry "import") bs
        (es.map fun e => (some (entryImports e, Norm.importGroup e), [], [])) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_importEntries h hl hf

theorem rb_targetFeatures (fs : List (UInt8 × String)) (hl : fs.length < 2 ^ 32)
    (h : ∀ p ∈ fs, p.2.utf8ByteSize < 2 ^ 32) :
    ∃ bs, Emits (Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) fs) bs ∧
      Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bs fs :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_targetFeatures fs hl h

theorem readNameData_namePayload {n : Target.Names} {labels : Bool} {o : Out}
    (h : Binary.run (namePayload n labels) = .ok o) :
    ∃ r, Binary.Names.readNameData ⟨o.bytes.toList.toArray⟩ = .ok r ∧ r.issues = [] ∧
      namesOf r.names = Norm.names n labels :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NamePayload.readNameData_namePayload h

/-! ## Code metadata

11. **Sections:** the content of a writer's `metadata.code.*` section (`hintSectionContent`)
   is read back by `hintSection`, with payloads as byte arrays (`Norm.hintEntries`).
12. **One section into the table:** on the writer's section `n` for `L`, `HintTable.read`
   is `codeHintStep L n` (no flags, nothing outside), and an absent (empty) section's step
   does nothing.
13. **The table:** reading the four sections in `hintSectionNames` order from `{}` gives a
   table whose hints agree with `L`'s nonempty hints offset by offset, whose priorities
   are `L`'s, whose function keys come from `L`, and which raises no flags. A hint is rebuilt
   field by field from `{}`, so an empty hint (no field) is not represented. -/

open Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode in
section

theorem rb_hintSection (es : Binary.HintEntries) (hf : Fits.hintEntries es) :
    ∃ bs, Emits (hintSectionContent es) bs ∧ Reads hintSection bs (Norm.hintEntries es) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.rb_hintSection es hf

/-- `Binary.codeMetadataSection` frames `hintSectionContent`. -/
theorem codeMetadataSection_eq (nm : String) (entries : Binary.HintEntries) :
    Binary.codeMetadataSection nm entries =
      (unless entries.isEmpty do
        Binary.customSection ("metadata.code." ++ nm) (hintSectionContent entries)) := rfl

/-- The writer's `entries` in `Binary.output` are `codeHintEntries` of its `indexed` list. -/
theorem codeHintEntries_writer (indexed : List (Nat × CodeMetadata × Binary.Out))
    (g : Target.Hints Nat → Option (List UInt8)) :
    codeHintEntries (writerCodeHints indexed) g =
      indexed.filterMap fun (fi, _, o) =>
        match Binary.hintPayloads o.hints.toList g with
        | [] => none
        | l => some (fi, l) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.codeHintEntries_writer indexed g

theorem codePriorityEntries_writer (indexed : List (Nat × CodeMetadata × Binary.Out)) :
    codePriorityEntries (writerCodeHints indexed) =
      indexed.filterMap fun (fi, c, _) =>
        c.priority.map fun p => (fi, [(0, Binary.priorityPayload p)]) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.codePriorityEntries_writer indexed

/-- `add` changes the hints of function `f` at offset `o` only. -/
theorem hintsAt_add (t : HintTable) (f o : Nat) (g : Target.Hints Nat → Target.Hints Nat)
    (f' off : Nat) :
    hintsAt off ((t.add f o g).hintsOf f') = if f' = f ∧ off = o then
      [g ((t.look f o).getD {})] else hintsAt off (t.hintsOf f') :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.hintsAt_add t f o g f' off

/-- **One writer section.** Reading the writer's section `n` for `L` is `codeHintStep L n`. -/
theorem read_codeHintSection (L : CodeHints) (hL : Fits.codeHints L) {n : String}
    (hn : n ∈ hintSectionNames) (t : HintTable) (base : Nat) {o : Binary.Out}
    (ho : (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o)) :
    t.read n base ⟨o.bytes⟩ = .ok (codeHintStep L n t) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.read_codeHintSection L hL hn t base ho

/-- A section the writer leaves out (no entries) changes nothing. -/
theorem codeHintStep_nil (L : CodeHints) {n : String} (hn : n ∈ hintSectionNames)
    (h : codeHintSection L n = []) (t : HintTable) : codeHintStep L n t = t :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.codeHintStep_nil L hn h t

/-- **The code-metadata loop on the writer's sections.** If every kept section is the
writer's content for its name, and every section that is not kept is one the writer leaves
out, then the decoder's table holds `L`'s nonempty hints at each (function, offset), `L`'s
priorities, only `L`'s functions, and no flags. -/
theorem readHintSections_codeHints (L : CodeHints) (hL : Fits.codeHints L)
    (hs : List (String × Nat × ByteArray))
    (hpres : ∀ n ∈ hintSectionNames, ∀ x, hs.find? (·.1 == n) = some x →
      ∃ o : Binary.Out, (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o) ∧
        x.2.2 = ⟨o.bytes⟩)
    (habs : ∀ n ∈ hintSectionNames, hs.find? (·.1 == n) = none → codeHintSection L n = []) :
    ∃ t, readHintSections hs = .ok t ∧ t.outside = [] ∧ t.normalized = [] ∧
      (∀ f, ((t.hintsOf f).map (·.1)).Nodup) ∧
      (∀ f off, hintsAt off (t.hintsOf f) = hintsAt off ((L.hintsOf f).filter (·.2 != {}))) ∧
      (∀ f, (t.priorities.find? (·.1 == f)).map (·.2) = L.priorityOf f) ∧
      (∀ f ∈ t.hints.map (·.1), f ∈ L.map (·.1)) ∧
      (∀ f ∈ t.priorities.map (·.1), f ∈ L.map (·.1)) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.readHintSections_codeHints L hL hs hpres habs

end

end Silmaril.Wasm.Wax.Full.Binary.Decode

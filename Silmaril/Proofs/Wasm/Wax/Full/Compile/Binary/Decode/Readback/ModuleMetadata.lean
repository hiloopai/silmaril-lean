module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleRoundtrip
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Metadata
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.HintTable
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.JoinNorm
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.HintValues

@[expose] public section

/-! # Module readback with names, `target_features` and import groups

`decodeModule_outputBytes_meta` extends `decodeModule_outputBytes` (`ModuleRoundtrip`) to
outputs whose metadata has names and target features, and whose encoding groups imports,
still without code metadata: `decodeModule` reads the writer's bytes back to the payload
(type names erased), `Norm.metadata` and `Norm.encoding`, with no flags.

1. **Writer.** A successful run went through `importEntries` (`output_importEntries`), whose
   entries `es` are then a pure value (`split_pure`), and through the `name` payload
   (`nameSection_ok`). Then `Binary.output` is the header followed by the frames of the known
   sections (`writerSectionsG`), `target_features` and `name` (`output_eqS`,
   `nameSection_eq'`).
2. **Section walk.** `stepK` is one step of `decodeModule`'s loop, custom sections included;
   `RunsK` chains the known-section walk of `ModuleRoundtrip` (with the import groups of
   `es`, `runs_importsG`) with the two custom steps (`runs_tf`, `runs_name`).
3. **Checks.** The layout has `target_features` and `name` where the writer puts them
   (`placement_tail`), and `decode_of_loopC` runs the checks and the bodies after the walk.

`decodeModule_outputBytes_code` (at the end) drops the condition on code metadata:

4. **Writer.** A successful run passed the index check and attached every body's hints
   (`output_code_ok`). Then `Binary.output` is the header, the known sections up to the data
   count (`writerPre`), the code-metadata sections (`hintSecs`), the code and data sections
   (`writerPost`), `target_features` and `name` (`output_eqH`).
5. **Section walk.** The decoder keeps each code-metadata section (`custom_hint`,
   `runs_hints`), with the writer's content (`HSpec`). Its loop over `hintSectionNames` is
   `readHintSections` (`forIn_foldlM`, `decode_of_loopH`), and the layout puts the sections
   between the data count and the code (`placement_hints`).
6. **Table and bodies.** A function whose index does not fit a `u32` carries nothing
   (`big_no_hints`), so `readHintSections_codeHints` applies to the writer's hints for the
   others (`LF`, `fits_LF`). The table agrees with each body's own hint table (`LW_filter_at`),
   whose values are the attached hints (`codeBody_hvals`), and `decodeBodies_ok_table` runs
   the bodies. The decoded metadata is `Norm.code` of the writer's (`cmeta_eq`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Writer -/

theorem importGroup_pure {n : Nat} {is : List Import} {m : String} (hne : is ≠ []) (hn : n ≠ 0)
    (hl : n ≤ is.length) (hm : ∀ i ∈ is.take n, i.module = m) :
    Binary.importGroup n is = pure (m, is.take n) := by
  obtain ⟨i, is', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have him : i.module = m := hm i (by simp)
  have hlen : ((i :: is').take (n' + 1)).length = n' + 1 := by simp at hl ⊢; omega
  unfold Binary.importGroup
  simp only [List.take_succ_cons, List.head?_cons, Option.map_some, Option.getD_some] at hlen hm ⊢
  simp only [List.mem_cons, forall_eq_or_imp] at hm
  simp [hlen, him]
  intro x hx h; exact (h (hm.2 x hx)).elim

theorem split_pure {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) : Binary.importEntries gs is = pure es := by
  induction h with
  | nil gs => cases gs <;> simp [Binary.importEntries]
  | alone i _ ih => rw [Binary.importEntries, ih]; simp
  | single i _ ih => rw [Binary.importEntries, ih]; simp
  | @byModule n gs is es m hne hn hl hm _ ih =>
    rw [Binary.importEntries.eq_4 _ _ _ hne, ih, importGroup_pure hne hn hl hm]
    simp only [pure_bind]
    generalize is.take n = grp
    rcases grp with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [byModuleEntry]
    · simp [byModuleEntry]
    · simp only [byModuleEntry]; split <;> simp_all
  | @byModuleAndDesc n gs is es m d hne hn hl hm _ ih =>
    rw [Binary.importEntries.eq_5 _ _ _ hne, ih,
      importGroup_pure hne hn hl (fun i hi => (hm i hi).1)]
    have hd : ∀ i ∈ is.take n, i.desc = d := fun i hi => (hm i hi).2
    obtain ⟨i, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hi : i.desc = d := hd i (by simp)
    simp only [List.take_succ_cons] at hd ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at hd
    simp [hi]
    intro x hx h; exact (h (hd.2 x hx)).elim

/-- The known sections `Binary.output` writes for an output without code metadata, with the
import entries `es` and the code entries `bodies`. -/
def writerSectionsG (m : Module) (es : List Binary.ImportEntry) (bodies : List Out) :
    List (Nat × Enc Unit) :=
  opt m.types.isEmpty (1, Binary.vec Binary.recType m.types) ++
  opt m.imports.isEmpty (2, Binary.vec Binary.importEntry es) ++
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
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) bodies) ++
  opt m.data.isEmpty (11, Binary.vec Binary.dataSegment m.data)

/-- The content of the `target_features` section. -/
def tfEnc (tf : List (UInt8 × String)) : Enc Unit := do
  Binary.name "target_features"
  Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) tf

/-- The `target_features` section, when there are features. -/
def tfSections (tf : List (UInt8 × String)) : List (Nat × Enc Unit) :=
  opt tf.isEmpty (0, tfEnc tf)

theorem output_eqS (m : Module) (n : Names) (tf : List (UInt8 × String)) (gs : List ImportGroup)
    (labels : Bool) (es : List Binary.ImportEntry) (himp : Binary.importEntries gs m.imports = pure es)
    (hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c)) :
    Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩ =
      (do Binary.bytes header
          (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf).forM fun p => Binary.sect p.1 p.2
          Binary.nameSection n labels) := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only at hcode himp
  cases start <;>
  · simp (config := { zeta := false }) only [Binary.output, ite_jp]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_zipIdx_pure (g := bodyOut)]
    · simp (config := { zeta := false }) only [pure_bind, List.zipIdx_map,
        List.filterMap_map, Function.comp_def, Prod.map, bodyOut_hints,
        List.find?_nil, Option.map_none, Option.getD_none, Array.toList_empty]
      simp only [Binary.hintPayloads, List.filterMap_nil, Option.map_none, filterMap_none,
        codeMetadataSection_nil, pure_bind, ite_seq, writerSectionsG, tfSections, listForM_append,
        forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
        bind_assoc, bind_pure_unit, header, List.append_nil, himp, Binary.customSection, tfEnc]
      rfl
    · rintro ⟨c, k⟩ hx
      obtain ⟨h1, h2, h3⟩ := hcode c (mem_of_mem_zipIdx hx)
      simp [h1, h2, h3]

theorem importEntries_nil' (gs : List ImportGroup) : Binary.importEntries gs [] = pure [] := by
  cases gs <;> simp [Binary.importEntries]

/-- A successful writer run went through its `importEntries` call. -/
theorem output_importEntries {o : Output} {s : Out} {r : Unit × Out}
    (h : (Binary.output o).run s = .ok r) :
    ∃ es, Binary.importEntries o.encoding.importGroups o.payload.imports = pure es ∧
      Split o.encoding.importGroups o.payload.imports es := by
  obtain ⟨m, md, ⟨gs, labels⟩⟩ := o
  simp only
  cases hi : m.imports.isEmpty
  · have key : ∃ s' es s'', (Binary.importEntries gs m.imports).run s' = .ok (es, s'') := by
      cases ht : m.types.isEmpty <;>
      · simp only [Binary.output, hi, ht, Bool.false_eq_true, ↓reduceIte] at h

        first
        | (obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨es, s₂, he, -⟩ := enc_bind_ok h
           exact ⟨_, _, _, he⟩)
        | (obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨es, s₂, he, -⟩ := enc_bind_ok h
           exact ⟨_, _, _, he⟩)
    obtain ⟨s', es, s'', he⟩ := key
    have hs := (importEntries_split gs m.imports he).2
    exact ⟨es, split_pure hs, hs⟩
  · rw [List.isEmpty_iff.mp hi, importEntries_nil']
    exact ⟨[], rfl, .nil gs⟩

/-- The content of the `name` section, with payload `no`. -/
def nameEnc (no : Out) : Enc Unit := do
  Binary.name "name"
  Binary.bytes no.bytes.toList

/-- The `name` section, framed, when its payload is not empty. -/
def nameSections (no : Out) : List (Nat × Enc Unit) :=
  opt no.bytes.isEmpty (0, nameEnc no)

theorem sub_pure {e : Enc Unit} {o : Out} (h : Binary.run e = .ok o) : Binary.sub e = pure o := by
  simp [Binary.sub, h]

theorem nameSection_eq' {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) :
    Binary.nameSection n labels = (nameSections no).forM fun p => Binary.sect p.1 p.2 := by
  rw [NamePayload.nameSection_eq, sub_pure h, pure_bind, nameSections]
  cases hb : no.bytes.isEmpty <;> simp [opt, Binary.customSection, nameEnc]

theorem sub_ok_run {e : Enc Unit} {s : Out} {r : Out × Out} (h : (Binary.sub e).run s = .ok r) :
    Binary.run e = .ok r.1 := by
  unfold Binary.sub at h
  cases he : Binary.run e with
  | error err => rw [he] at h; cases h
  | ok o => rw [he] at h; cases h; rfl

/-- A successful `name` section run went through its payload. -/
theorem nameSection_ok {n : Names} {labels : Bool} {s : Out} {r : Unit × Out}
    (h : (Binary.nameSection n labels).run s = .ok r) :
    ∃ no, Binary.run (namePayload n labels) = .ok no := by
  rw [NamePayload.nameSection_eq] at h
  obtain ⟨o, s₁, h₁, -⟩ := enc_bind_ok h
  exact ⟨o, sub_ok_run h₁⟩

theorem readNameData_empty :
    Silmaril.Wasm.Binary.Names.readNameData ⟨#[]⟩ = .ok { entries := [], issues := [] } := by
  rfl

theorem names_of_empty {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) (he : no.bytes.isEmpty = true) :
    Norm.names n labels = {} := by
  obtain ⟨r, hr, -, hn⟩ := NamePayload.readNameData_namePayload h
  have : no.bytes.toList.toArray = #[] := by
    have : no.bytes = #[] := by simpa using he
    simp [this]
  rw [this, readNameData_empty] at hr
  cases hr
  rw [← hn]; rfl

/-! ## The section walk, with custom sections -/

/-- One step of `decodeModule`'s section loop: the `k`th section. -/
def stepK (a : Acc) (x : RawSection × Nat) : Except Error Acc :=
  if x.1.id = 0 then a.custom x.2 x.1 else a.known x.1

theorem forIn_stepK : ∀ (l : List (RawSection × Nat)) (a : Acc),
    forIn l a (fun x r => if x.1.id = 0 then (do
        let y ← r.custom x.2 x.1
        pure (ForInStep.yield y)) else do
        let y ← r.known x.1
        pure (ForInStep.yield y)) = l.foldlM stepK a
  | [], _ => rfl
  | x :: l, a => by
    rw [List.forIn_cons, List.foldlM_cons]
    unfold stepK
    split
    · simp only [bind_assoc, pure_bind]
      congr 1; funext y; exact forIn_stepK l y
    · simp only [bind_assoc, pure_bind]
      congr 1; funext y; exact forIn_stepK l y

theorem foldlM_stepK_known : ∀ (r : List RawSection) (k : Nat) (a : Acc), (∀ s ∈ r, s.id ≠ 0) →
    (r.zipIdx k).foldlM stepK a = r.foldlM Acc.known a
  | [], _, _, _ => rfl
  | s :: r, k, a, h => by
    rw [List.zipIdx_cons, List.foldlM_cons, List.foldlM_cons]
    simp only [stepK, h s List.mem_cons_self, ↓reduceIte]
    congr 1; funext y
    exact foldlM_stepK_known r (k + 1) y fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- `RunsK L P Q`: the loop, over sections with ids and payloads `L` from any position,
takes `P` to `Q`. -/
def RunsK (L : List (Nat × List UInt8)) (P Q : Acc → Prop) : Prop :=
  ∀ r : List RawSection, r.map idp = L → ∀ k a, P a →
    ∃ a', (r.zipIdx k).foldlM stepK a = .ok a' ∧ Q a'

theorem RunsK.ofRuns {L : List (Nat × List UInt8)} {P Q : Acc → Prop} (h : Runs L P Q)
    (h0 : ∀ x ∈ L, x.1 ≠ 0) : RunsK L P Q := by
  intro r hr k a ha
  obtain ⟨a', e, q⟩ := h r hr a ha
  refine ⟨a', ?_, q⟩
  rw [foldlM_stepK_known r k a fun s hs => ?_, e]
  have := h0 (idp s) (hr ▸ List.mem_map_of_mem hs)
  exact this

theorem RunsK.append {L₁ L₂ : List (Nat × List UInt8)} {P Q R : Acc → Prop}
    (h₁ : RunsK L₁ P Q) (h₂ : RunsK L₂ Q R) : RunsK (L₁ ++ L₂) P R := by
  intro r hr k a ha
  obtain ⟨r₁, r₂, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hr
  obtain ⟨a₁, f₁, q₁⟩ := h₁ r₁ e1 k a ha
  obtain ⟨a₂, f₂, q₂⟩ := h₂ r₂ e2 (k + r₁.length) a₁ q₁
  exact ⟨a₂, by rw [List.zipIdx_append, List.foldlM_append, f₁, ok_bind, f₂], q₂⟩

theorem RunsK.nil {P Q : Acc → Prop} (h : ∀ a, P a → Q a) : RunsK [] P Q := by
  intro r hr k a ha
  rw [List.map_eq_nil_iff] at hr
  subst hr
  exact ⟨a, rfl, h a ha⟩

theorem RunsK.custom {bs : List UInt8} {P Q : Acc → Prop}
    (h : ∀ a s k, P a → s.id = 0 → s.payload = bs → ∃ a', Acc.custom a k s = .ok a' ∧ Q a') :
    RunsK [(0, bs)] P Q := by
  intro r hr k a ha
  rw [List.map_eq_singleton_iff] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  simp only [idp, Prod.mk.injEq] at hs
  obtain ⟨a', e, q⟩ := h a s k ha hs.1 hs.2
  exact ⟨a', by simp [stepK, hs.1, e], q⟩

theorem RunsK.opt {c : Bool} {bs : List UInt8} {P Q : Acc → Prop}
    (hskip : c = true → ∀ a, P a → Q a)
    (hstep : c = false → ∀ a s k, P a → s.id = 0 → s.payload = bs →
      ∃ a', Acc.custom a k s = .ok a' ∧ Q a') :
    RunsK (opt c (0, bs)) P Q := by
  cases c
  · exact RunsK.custom (hstep rfl)
  · exact RunsK.nil (hskip rfl)

/-- The decoder's import groups for written entries `es`. -/
def groupsOf (es : List Binary.ImportEntry) : List ImportGroup :=
  if (es.map Norm.importGroup).all (· == .single) then [] else es.map Norm.importGroup

theorem step_importsG {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat}
    {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M [] H dc B 1 a) (hid : s.id = 2) (hne : CountNZ s.payload)
    {es : List Binary.ImportEntry}
    (hp : runPayload (vec importEntry "import") 2 s.payloadOffset ⟨s.payload.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside)))) :
    ∃ a', Acc.known a s = .ok a' ∧
      Inv { M with imports := es.flatMap entryImports } (groupsOf es) H dc B 2 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 1)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  refine ⟨?_, ?_, hd, hb, hn, htf, hh, hx, by simpa using ho, by simpa using hno, by simp, hnr, htr⟩
  · simp [hm, List.flatMap_map]
  · simp [groupsOf, Function.comp_def]

theorem runs_importsG {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat}
    {B : List ByteArray} {gs : List ImportGroup} (is : List Import) (es : List Binary.ImportEntry)
    (hs : Split gs is es) (bs : List UInt8) (hM : M.imports = [])
    (hne : is.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bs.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside)))) :
    Runs (opt is.isEmpty (2, bs)) (Inv M [] H dc B 1)
      (Inv { M with imports := is } (groupsOf es) H dc B 2) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : is = [] := List.isEmpty_iff.mp hc
    subst this
    obtain rfl : es = [] := by
      cases hs with
      | nil => rfl
      | byModule _ h => exact absurd rfl h
      | byModuleAndDesc _ _ h => exact absurd rfl h
    have : { M with imports := ([] : List Import) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact (by simpa [groupsOf] using ha.mono (by omega) : Inv M [] H dc B 2 a)
  · subst hpl
    have := step_importsG ha hid (hne hc) (hp _)
    rwa [split_flatMap hs] at this

/-! ### Custom sections -/

/-- The accumulator once the known sections are read, while custom sections come. -/
structure InvC (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray)
    (N : Names) (TF : List (UInt8 × String)) (a : Acc) : Prop where
  m : a.m = M
  groups : a.groups = G
  dataCount : a.dataCount = dc
  bodies : a.bodies.map (·.2) = B
  names : a.names = N
  tf : a.targetFeatures = TF
  hints : a.hintSections = []
  extras : a.extras = []
  outside : a.outside = []
  normalized : a.normalized = []

theorem Inv.toC {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {r : Nat} {a : Acc} (h : Inv M G [] dc B r a) :
    InvC M G dc B {} [] a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false :=
  ⟨⟨h.m, h.groups, h.dataCount, h.bodies, h.names, h.tf, h.hints, h.extras, h.outside,
    h.normalized⟩, h.nameRead, h.tfRead⟩

theorem customName_of {s : RawSection} {nm : String} {bn X : List UInt8} (hn : Reads name bn nm)
    (hp : s.payload = bn ++ X) :
    customName s = .ok (nm, s.payloadOffset + bn.length, ⟨X.toArray⟩) := by
  have := hn { bytes := ⟨s.payload.toArray⟩ } X (by simp) (by simp [Cursor.rest, hp])
  unfold customName
  simp only [this]
  congr 3
  · simp
  apply ByteArray.ext
  simp only [ByteArray.data_extract]
  apply Array.ext'
  simp [hp, ByteArray.size]

theorem name_tf : ∃ bn, Emits (Binary.name "target_features") bn ∧ Reads name bn "target_features" :=
  rb_name _ (by decide)

theorem name_name : ∃ bn, Emits (Binary.name "name") bn ∧ Reads name bn "name" :=
  rb_name _ (by decide)

theorem runs_tf {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    (tf : List (UInt8 × String)) {bn bT : List UInt8} (hn : Reads name bn "target_features")
    (hr : Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bT tf) :
    RunsK (opt tf.isEmpty (0, bn ++ bT))
      (fun a => InvC M G dc B {} [] a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false)
      (fun a => InvC M G dc B {} tf a ∧ a.nameRead = false) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [List.isEmpty_iff.mp hc]; exact ⟨ha.1, ha.2.1⟩
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr, htr⟩ := ha
    refine ⟨_, custom_targetFeatures a k s (customName_of hn hpl) hr, ?_, hnr⟩
    exact ⟨hm, hg, hd, hb, hnm, by simp [htf], hh, hx, ho, by simp [hno, htr]⟩

theorem runs_name {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {TF : List (UInt8 × String)} {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) {bn : List UInt8} (hn : Reads name bn "name") :
    RunsK (opt no.bytes.isEmpty (0, bn ++ no.bytes.toList))
      (fun a => InvC M G dc B {} TF a ∧ a.nameRead = false)
      (InvC M G dc B (Norm.names n labels) TF) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [names_of_empty h hc]; exact ha.1
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr⟩ := ha
    refine ⟨_, NamePayload.custom_name h a k s (customName_of hn hpl) hnr, ?_⟩
    exact ⟨hm, hg, hd, hb, rfl, htf, hh, hx, ho, hno⟩

/-! ### Placement -/

theorem zipIdx_filter_gt {α : Type} (K : List α) (k : Nat) (h : K.length ≤ k) :
    (K.zipIdx 0).filter (fun x => decide (x.2 > k)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨-, h1, -⟩ := List.mem_zipIdx hx
  simp; omega

theorem zipIdx_filterMap_known (K : List (Nat × Option String × Nat)) (hK : ∀ x ∈ K, x.1 ≠ 0)
    {β : Type} (f : (Nat × Option String × Nat) × Nat → Option β)
    (hf : ∀ x, x.1.1 ≠ 0 → f x = none) : (K.zipIdx 0).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  exact hf x (hK _ (mem_of_mem_zipIdx (x := x.1) (k := x.2) hx))

/-- The writer's layout: known sections, then `target_features` and `name` (each optional). -/
theorem placement_tail (K : List (Nat × Option String × Nat)) (hK : ∀ x ∈ K, x.1 ≠ 0)
    (c₁ c₂ : Bool) (o₁ o₂ : Nat) :
    placementIssues (K ++ (opt c₁ (0, some "target_features", o₁) ++ opt c₂ (0, some "name", o₂))) =
      [] := by
  unfold placementIssues
  cases c₁ <;> cases c₂ <;>
    simp only [opt, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
      List.zipIdx_append, List.filterMap_append] <;>
    rw [zipIdx_filterMap_known K hK _ (fun x hx => by simp [hx])] <;>
    simp [List.filter_append, zipIdx_filter_gt K _ (Nat.le_refl _), List.zipIdx_cons]

/-! ### After the walk -/

/-- The layout `decodeModule` reports for the sections `secs`. -/
def layOf (secs : List RawSection) : List (Nat × Option String × Nat) :=
  secs.map fun s =>
    (s.id, if s.id = 0 then Option.map (fun x => x.1) (customName s).toOption else none, s.offset)

theorem decode_of_loopC (bs : List UInt8) (secs : List RawSection) (hs : splitModule bs = .ok secs)
    (a : Acc) (hloop : (secs.zipIdx 0).foldlM stepK {} = .ok a)
    (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray) (N : Names)
    (TF : List (UInt8 × String)) (hinv : InvC M G dc B N TF a)
    (hfc : M.functions.length = B.length)
    (hdc : dc = if M.data.isEmpty then none else some M.data.length)
    (codes : List Code) (hbodies : decodeBodies a {} = .ok (codes, [], []))
    (hlay : placementIssues (layOf secs) = []) :
    ∃ d, decodeModule ⟨bs.toArray⟩ = .ok d ∧ d.output.payload = { M with code := codes } ∧
      d.output.metadata = { names := N, targetFeatures := TF } ∧
      d.output.encoding = { importGroups := G } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno⟩ := hinv
  have hlen : a.bodies.length = B.length := by rw [← hb, List.length_map]
  unfold decodeModule
  simp only [hs, ok_bind]
  rw [forIn_stepK, hloop]
  simp only [ok_bind, hm, hlen, hfc, hd, hdc]
  simp only [layOf] at hlay
  simp only [hh, List.find?_nil, hintSectionNames, List.forIn_cons, List.forIn_nil, pure_bind]
  by_cases hde : M.data.isEmpty = true
  · simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩
  · have hne : M.data.length ≠ 0 := by simpa using hde
    simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies, Bool.false_eq_true, hne]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩

/-! ## Assembly helpers -/

theorem writerSectionsG_ids (m : Module) (es : List Binary.ImportEntry) (bodies : List Out) :
    ∀ p ∈ writerSectionsG m es bodies, p.1 ≠ 0 ∧ p.1 < 256 := by
  intro p hp
  simp only [writerSectionsG, List.mem_append] at hp
  rcases hp with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | (rw [mem_opt_fst h]; decide)
    | (cases hs : m.start <;> simp_all)

theorem custom_ids {c : Bool} {e : Enc Unit} : ∀ p ∈ opt c (0, e), p.1 < 256 := by
  intro p hp; rw [mem_opt_fst hp]; decide

theorem RunsK.post {L : List (Nat × List UInt8)} {P Q Q' : Acc → Prop} (h : RunsK L P Q)
    (hq : ∀ a, Q a → Q' a) : RunsK L P Q' := by
  intro r hr k a ha
  obtain ⟨a', e, q⟩ := h r hr k a ha
  exact ⟨a', e, hq a' q⟩

theorem layOf_opt {c : Bool} {bn X : List UInt8} {nm : String} (hn : Reads name bn nm)
    {r : List RawSection} (hr : r.map idp = opt c (0, bn ++ X)) :
    ∃ o, layOf r = opt c (0, some nm, o) := by
  cases c
  · simp only [opt, Bool.false_eq_true, ↓reduceIte, List.map_eq_singleton_iff] at hr
    obtain ⟨s, rfl, hs⟩ := hr
    simp only [idp, Prod.mk.injEq] at hs
    refine ⟨s.offset, ?_⟩
    simp [layOf, opt, hs.1, customName_of hn hs.2, Except.toOption]
  · simp only [opt, ↓reduceIte, List.map_eq_nil_iff] at hr
    subst hr
    exact ⟨0, rfl⟩

/-- The writer's feature vector ran: its length and names fit. -/
theorem tf_bounds {tf : List (UInt8 × String)} {s : Out} {r : Unit × Out}
    (h : (Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) tf).run s = .ok r) :
    tf.length < 2 ^ 32 ∧ ∀ p ∈ tf, p.2.utf8ByteSize < 2 ^ 32 := by
  have hw := NamePayload.wrote_vec (fun (p, n) => do Binary.bytes [p]; Binary.name n)
    (fun x => [x.1] ++ NamePayload.nameBytes x.2) (fun x => True ∧ x.2.utf8ByteSize < 2 ^ 32)
    (fun x => NamePayload.wrote_bind (NamePayload.wrote_of_emits (emits_bytes [x.1]))
      (NamePayload.wrote_name x.2)) tf
  obtain ⟨⟨hl, hp⟩, -⟩ := hw s r.2 r.1 h
  exact ⟨hl, fun p hm => (hp p hm).2⟩

/-! ## Module readback with names, features and import groups -/

theorem decodeModule_outputBytes_meta (o : Output) (hf : Fits.module o.payload)
    (hmc : o.metadata.code = [])
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨m, ⟨n, tf, mc⟩, ⟨gs, labels⟩⟩ := o
  simp only at hmc hf hpos hcov ⊢
  subst hmc
  have hcf : ∀ c ∈ m.code, Binary.codeBody c = pure (bodyOut c) ∧
      ∀ x, BodyOK (x, ⟨(bodyOut c).bytes⟩) c := fun c hc =>
    code_facts c (hf.code c hc).1 (hf.code c hc).2.1 (hf.code c hc).2.2
  have hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c) := fun c hc =>
    ⟨hasHints_false (hintFree_list _ (hf.code c hc).2.2), attachHints_nil _, (hcf c hc).1⟩
  -- the writer's run
  obtain ⟨r, hr, rfl⟩ : ∃ r, (Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩).run {} =
      .ok ((), r) ∧ b = ⟨r.bytes⟩ := by
    simp only [Binary.outputBytes, Binary.run] at hb
    revert hb
    cases (Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩).run {} with
    | error e => intro hb; cases hb
    | ok p => intro hb; cases hb; exact ⟨p.2, rfl, rfl⟩
  obtain ⟨es, himp, hsplit⟩ := output_importEntries hr
  simp only at himp hsplit
  rw [output_eqS m n tf gs labels es himp hcode] at hr
  obtain ⟨no, hno⟩ : ∃ no, Binary.run (namePayload n labels) = .ok no := by
    obtain ⟨_, _, _, h⟩ := enc_bind_ok hr
    obtain ⟨_, _, _, h⟩ := enc_bind_ok h
    exact nameSection_ok h
  rw [nameSection_eq' hno] at hr
  have hr' : (Binary.bytes header >>= fun _ =>
      (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no).forM
        fun p => Binary.sect p.1 p.2).run {} = .ok ((), r) := by
    rw [← hr, listForM_append]
  obtain ⟨qs, hq, hsplitM⟩ := splitModule_write _ (fun p hp => by
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact (writerSectionsG_ids m es _ p hp).2
    · exact custom_ids p hp
    · exact custom_ids p hp) hr'
  -- the bodies fit their `u32` sizes, since the writer succeeded
  have hbody : ∀ o ∈ m.code.map bodyOut, o.bytes.size < 2 ^ 32 := by
    intro o ho
    have hcne : m.code.isEmpty = false := by
      cases hc : m.code with
      | nil => rw [hc] at ho; cases ho
      | cons _ _ => rfl
    have hmem : (10, Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)) ∈
        writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no := by
      simp [writerSectionsG, opt, hcne]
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
  -- the features fit, since the writer succeeded
  have htfb : tf.length < 2 ^ 32 ∧ ∀ p ∈ tf, p.2.utf8ByteSize < 2 ^ 32 := by
    cases htf : tf.isEmpty
    · have hmem : (0, tfEnc tf) ∈
          writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no := by
        simp [tfSections, opt, htf]
      obtain ⟨y, hy⟩ := mapM_ok_mem hq _ hmem
      simp only [Binary.run] at hy
      cases hrun : (tfEnc tf).run {} with
      | error e => rw [hrun] at hy; cases hy
      | ok q =>
        obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
        exact tf_bounds h₂
    · rw [List.isEmpty_iff.mp htf]; simp
  -- each section's payload: its bytes, read back
  obtain ⟨bT, eT, rT⟩ := rb_types m.types hf.types_len hf.types
  have nT := countNZ_of_vec hf.types_len (fun t ht => ⟨_, (rb_recType t (hf.types t ht)).choose_spec.1⟩) eT
  have hImpLen : es.length < 2 ^ 32 := Nat.lt_of_le_of_lt (split_length hsplit) hf.imports_len
  have hImp : ∀ e ∈ es, Fits.importEntry e :=
    split_fits hsplit hf.imports_len fun i hi => hf.imports i hi
  obtain ⟨bI, eI, rI⟩ := rb_importSection es hImpLen hImp
  have nI : m.imports.isEmpty = false → CountNZ bI := by
    intro hne
    refine countNZ_of_vec hImpLen (fun e he => ⟨_, (rb_importEntry e (hImp e he)).choose_spec.1⟩) eI ?_
    have := split_flatMap hsplit
    cases es with
    | nil => simp at this; rw [this] at hne; cases hne
    | cons _ _ => rfl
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
  obtain ⟨bTF, eTF, rTF⟩ := rb_targetFeatures tf htfb.1 htfb.2
  obtain ⟨bnT, enT, rnT⟩ := name_tf
  obtain ⟨bnN, enN, rnN⟩ := name_name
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
  let PLk : List (Nat × List UInt8) :=
    opt m.types.isEmpty (1, bT) ++ opt m.imports.isEmpty (2, bI) ++
    opt m.functions.isEmpty (3, bF) ++ opt m.tables.isEmpty (4, bTb) ++
    opt m.memories.isEmpty (5, bM) ++ opt m.tags.isEmpty (13, bTg) ++
    opt m.globals.isEmpty (6, bG) ++ opt m.exports.isEmpty (7, bE) ++
    (m.start.map fun (x : Nat) => (8, sleb x)).toList ++ opt m.elem.isEmpty (9, bEl) ++
    opt m.data.isEmpty (12, uleb m.data.length) ++
    opt m.code.isEmpty (10, uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) ++
    opt m.data.isEmpty (11, bD)
  let PT : List (Nat × List UInt8) := opt tf.isEmpty (0, bnT ++ bTF)
  let PN : List (Nat × List UInt8) := opt no.bytes.isEmpty (0, bnN ++ no.bytes.toList)
  have hqK : (writerSectionsG m es (m.code.map bodyOut)).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok PLk := by
    simp only [writerSectionsG, List.mapM_append, mapM_opt (run_of_emits eT), mapM_opt (run_of_emits eI),
      mapM_opt (run_of_emits eF), mapM_opt (run_of_emits eTb'), mapM_opt (run_of_emits eM),
      mapM_opt (run_of_emits eTg), mapM_opt (run_of_emits eG), mapM_opt (run_of_emits eE),
      mapM_start m.start hf.start, mapM_opt (run_of_emits eEl),
      mapM_opt (run_of_emits (emits_u32 "data count" hf.data_len)), mapM_opt (run_of_emits eC),
      mapM_opt (run_of_emits eD), ok_bind, except_pure]
    rfl
  have hqT : (tfSections tf).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PT := mapM_opt (run_of_emits (emits_seq enT eTF))
  have hqN : (nameSections no).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PN := mapM_opt (run_of_emits (emits_seq enN (emits_bytes no.bytes.toList)))
  have hq' : (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok (PLk ++ PT ++ PN) := by
    rw [List.mapM_append, List.mapM_append, hqK, hqT, hqN]; rfl
  rw [hq'] at hq
  have hqs : PLk ++ PT ++ PN = qs := Except.ok.inj hq
  rw [← hqs] at hsplitM
  obtain ⟨rs, hrs, hrsm⟩ : ∃ rs, splitModule r.bytes.toList = .ok rs ∧ rs.map idp = PLk ++ PT ++ PN := by
    revert hsplitM
    cases splitModule r.bytes.toList with
    | error e => intro h; cases h
    | ok rs => intro h; exact ⟨rs, rfl, (Except.ok.inj h)⟩
  have h0K : ∀ x ∈ PLk, x.1 ≠ 0 := by
    intro x hx
    have h1 : x.1 ∈ (writerSectionsG m es (m.code.map bodyOut)).map (·.1) := by
      rw [← mapM_fst hqK]; exact List.mem_map_of_mem hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
    rw [← hpe]
    exact (writerSectionsG_ids m es _ p hp).1
  -- the section walk
  have hpI : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bI.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside))) :=
    fun base => runPayload_of_readsN (readsN_of_reads rI) 2 base
  have hR := Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (runs_types (M := {}) (G := []) (H := []) (dc := none) (B := []) m.types bT rfl nT
      fun base => runPayload_of_readsN (readsN_of_reads rT) 1 base)
    (runs_importsG m.imports es hsplit bI rfl nI hpI))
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
  have hRK := RunsK.append (RunsK.append (RunsK.post (RunsK.ofRuns hR h0K) fun a ha => ha.toC)
    (runs_tf tf rnT rTF)) (runs_name hno rnN)
  obtain ⟨a, hloop, hinv⟩ := hRK rs hrsm 0 {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun x hx => by cases hx), rfl, rfl⟩
  -- the layout
  have hlay : placementIssues (layOf rs) = [] := by
    obtain ⟨rKT, rN, hrs1, e1, eN⟩ := List.map_eq_append_iff.mp hrsm
    obtain ⟨rK, rT, hrs2, eK, eT⟩ := List.map_eq_append_iff.mp e1
    obtain ⟨o₁, l₁⟩ := layOf_opt rnT eT
    obtain ⟨o₂, l₂⟩ := layOf_opt rnN eN
    have hl : layOf rs = layOf rK ++ (layOf rT ++ layOf rN) := by
      rw [hrs1, hrs2]; simp [layOf]
    rw [hl, l₁, l₂]
    refine placement_tail _ (fun x hx => ?_) _ _ _ _
    simp only [layOf, List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact h0K (idp s) (eK ▸ List.mem_map_of_mem hs)
  have hbodies := decodeBodies_ok a m.code
    (forall2_of_map (g := fun c => ⟨(bodyOut c).bytes⟩) (by rw [hinv.bodies]; simp [bodies])
      fun c hc => (hcf c hc).2)
  obtain ⟨d, hd, h1, h2, h3, h4, h5, h6⟩ := decode_of_loopC r.bytes.toList rs hrs a hloop _ _ _ _ _ _
    hinv (by simp [bodies, hf.functions_code]) rfl m.code hbodies hlay
  refine ⟨d, by simpa using hd, ?_, ?_, ?_, h4, h5, h6⟩
  · rw [h1]
  · rw [h2]; simp [Norm.metadata, Norm.code, sortByIdx]
  · have hrun : (Binary.importEntries gs m.imports).run {} = .ok (es, {}) := by rw [himp]; rfl
    rw [h3]
    simp only [Norm.encoding, groupsOf, importEntries_groups hrun hpos hcov]

/-! ## Module readback with code metadata: the writer -/

/-- The code metadata `Binary.output` uses for the body at position `k` (`cmd k`). -/
def cmdOf (md : Metadata) (k : Nat) : CodeMetadata :=
  ((md.code.find? (·.1 == k)).map (·.2)).getD {}

/-- A successful `mapM` ran each element successfully. -/
theorem enc_mapM_ok_mem {α β : Type} {f : α → Enc β} :
    ∀ {l : List α} {s : Out} {r : List β × Out}, (l.mapM f).run s = .ok r →
      ∀ x ∈ l, ∃ s' r', (f x).run s' = .ok r'
  | [], _, _, _, x, hx => by cases hx
  | y :: l, s, r, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨u, s₁, h₁, h₂⟩ := bind_ok_left h
    obtain ⟨v, s₂, h₃, -⟩ := bind_ok_left h₂
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, _, h₁⟩
    · exact enc_mapM_ok_mem h₃ x hx

/-- A successful writer run passed the index check of the code metadata and attached the
hints of every hint-free body. -/
theorem output_code_ok {m : Module} {md : Metadata} {gs : List ImportGroup} {labels : Bool}
    {s : Out} {r : Unit × Out} (h : (Binary.output ⟨m, md, ⟨gs, labels⟩⟩).run s = .ok r) :
    (md.code.any fun x => decide (x.1 ≥ m.code.length)) = false ∧
    ∀ x ∈ m.code.zipIdx, Binary.hasHints x.1.body = false →
      ∃ b', attachHints (cmdOf md x.2).hints x.1.body = .ok b' := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only
  cases start <;> cases hi : imports.isEmpty <;>
  · simp (config := { zeta := false }) only [Binary.output, ite_jp] at h
    simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
    repeat (obtain ⟨_, _, _, h⟩ := enc_bind_ok h)
    split at h
    · obtain ⟨_, _, h1, -⟩ := enc_bind_ok h
      simp [Binary.fail, StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h1
    · rename_i hany
      refine ⟨by simpa using hany, fun x hx hh => ?_⟩
      split at h
      · rename_i hc
        rw [List.isEmpty_iff.mp hc] at hx; cases hx
      · obtain ⟨_, _, hm, -⟩ := enc_bind_ok h
        obtain ⟨s', r', hF⟩ := enc_mapM_ok_mem hm x hx
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at hF
        split at hF
        · rename_i b hb
          exact ⟨b, hb⟩
        · simp [Binary.fail, StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hF

/-- The writer's `indexed` list for its code entries `outs`. -/
def indexedOf (m : Module) (md : Metadata) (outs : List Out) : List (Nat × CodeMetadata × Out) :=
  outs.zipIdx.map fun x => (m.numFuncImports + x.2, cmdOf md x.2, x.1)

/-- The content of a code-metadata custom section: its name, then its entries. -/
def hintEnc (nm : String) (es : Binary.HintEntries) : Enc Unit := do
  Binary.name nm
  hintSectionContent es

/-- The writer's code-metadata sections for `L`, in `hintSectionNames` order, each when it
has entries. -/
def hintSecs (L : CodeHints) : List (Nat × Enc Unit) :=
  hintSectionNames.flatMap fun nm => opt (codeHintSection L nm).isEmpty (0, hintEnc nm (codeHintSection L nm))

/-- The known sections `Binary.output` writes before the code-metadata sections (ranks up
to the data count), with the import entries `es`. -/
def writerPre (m : Module) (es : List Binary.ImportEntry) : List (Nat × Enc Unit) :=
  opt m.types.isEmpty (1, Binary.vec Binary.recType m.types) ++
  opt m.imports.isEmpty (2, Binary.vec Binary.importEntry es) ++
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
  opt m.data.isEmpty (12, Binary.u32 m.data.length "data count")

/-- The code and data sections, with the code entries `bodies`. -/
def writerPost (m : Module) (bodies : List Out) : List (Nat × Enc Unit) :=
  opt m.code.isEmpty (10, Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) bodies) ++
  opt m.data.isEmpty (11, Binary.vec Binary.dataSegment m.data)

/-- The known sections `Binary.output` writes, with the import entries `es`, the code
entries `bodies`, and the code-metadata sections `H` between the data count and the code. -/
def writerSectionsH (m : Module) (es : List Binary.ImportEntry) (bodies : List Out)
    (H : List (Nat × Enc Unit)) : List (Nat × Enc Unit) :=
  writerPre m es ++ H ++ writerPost m bodies

theorem hintSecs_nil : hintSecs [] = [] := by
  simp [hintSecs, hintSectionNames, codeHintSection, codeHintEntries, codePriorityEntries, opt]

theorem hintSecs_forM (L : CodeHints) : (hintSecs L).forM (fun p => Binary.sect p.1 p.2) = (do
    Binary.codeMetadataSection "branch_hint" (codeHintEntries L Binary.branchPayload)
    Binary.codeMetadataSection "instr_freq" (codeHintEntries L Binary.freqPayload)
    Binary.codeMetadataSection "call_targets" (codeHintEntries L Binary.targetsPayload)
    Binary.codeMetadataSection "compilation_priority" (codePriorityEntries L)) := by
  simp only [hintSecs, hintSectionNames, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    listForM_append, forM_opt, codeMetadataSection_eq, Binary.customSection, hintEnc, codeHintSection]
  rfl

theorem mapM_zipIdx_pure' {α β : Type} {F : α × Nat → Enc β} {g : α × Nat → β} :
    ∀ {l : List α} {k : Nat}, (∀ x ∈ l.zipIdx k, F x = pure (g x)) →
      (l.zipIdx k).mapM F = pure ((l.zipIdx k).map g)
  | [], _, _ => by simp
  | a :: l, k, h => by
    rw [List.zipIdx_cons, List.mapM_cons, h (a, k) (by simp),
      mapM_zipIdx_pure' (fun x hx => h x (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hx))]
    simp

/-- **The writer, with code metadata.** Once the index check passes and each body's hints
attach (`g` gives the written body), `Binary.output` is the header followed by the frames of
the known sections, the code-metadata sections between the data count and the code, then
`target_features` and `name`. -/
theorem output_eqH (m : Module) (md : Metadata) (gs : List ImportGroup) (labels : Bool)
    (es : List Binary.ImportEntry) (himp : Binary.importEntries gs m.imports = pure es)
    (hidx : (md.code.any fun x => decide (x.1 ≥ m.code.length)) = false)
    (g : Code × Nat → Out)
    (hcode : ∀ x ∈ m.code.zipIdx, Binary.hasHints x.1.body = false ∧ ∃ b',
      attachHints (cmdOf md x.2).hints x.1.body = .ok b' ∧
      Binary.codeBody { x.1 with body := b' } = pure (g x)) :
    Binary.output ⟨m, md, ⟨gs, labels⟩⟩ =
      (do Binary.bytes header
          (writerSectionsH m es (m.code.zipIdx.map g)
              (hintSecs (writerCodeHints (indexedOf m md (m.code.zipIdx.map g)))) ++
            tfSections md.targetFeatures).forM fun p => Binary.sect p.1 p.2
          Binary.nameSection md.names labels) := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only at hcode himp hidx ⊢
  cases code with
  | nil =>
    cases start <;>
    · simp (config := { zeta := false }) only [Binary.output, ite_jp]
      simp only [hidx, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      simp only [pure_bind, ite_seq, writerSectionsH, writerPre, writerPost, tfSections,
        listForM_append,
        forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
        bind_assoc, bind_pure_unit, header, List.append_nil, himp, Binary.customSection, tfEnc,
        List.zipIdx_nil, List.map_nil, indexedOf, writerCodeHints, hintSecs_nil, List.isEmpty_nil,
        ↓reduceIte]
      rfl
  | cons c cs =>
    cases start <;>
    · simp (config := { zeta := false }) only [Binary.output, ite_jp]
      simp only [hidx, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
      rw [mapM_zipIdx_pure' (g := g)]
      · simp only [pure_bind, ite_seq, writerSectionsH, writerPre, writerPost, tfSections,
          listForM_append,
          forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
          bind_assoc, bind_pure_unit, header, List.append_nil, himp, Binary.customSection, tfEnc,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hintSecs_forM, codeHintEntries_writer,
          codePriorityEntries_writer, indexedOf, cmdOf]
        rfl
      · rintro ⟨c', k⟩ hx
        obtain ⟨h1, b', h2, h3⟩ := hcode _ hx
        simp only at h1 h2 h3 ⊢
        simp only [cmdOf] at h2
        simp [h1, h2, h3]

/-! ## `Norm.code` as the decoder builds it -/

theorem sortByIdx_lt {α : Type} {l : List (Nat × α)} (hd : (l.map (·.1)).Nodup) :
    (sortByIdx l).Pairwise fun a b => a.1 < b.1 := by
  have hle : (sortByIdx l).Pairwise fun a b => a.1 ≤ b.1 :=
    (List.pairwise_mergeSort (le := fun a b => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) l).imp
      fun h => by simpa using h
  have hd' : ((sortByIdx l).map (·.1)).Nodup := ((sortByIdx_perm l).map _).nodup_iff.mpr hd
  have hne : (sortByIdx l).Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.mp hd'
  exact (hle.and hne).imp fun ⟨h₁, h₂⟩ => by omega

/-- Two lists sorted by strictly increasing keys with the same elements are equal. -/
theorem eq_of_perm_keys_lt {α : Type} :
    ∀ {l₁ l₂ : List (Nat × α)}, l₁.Perm l₂ → l₁.Pairwise (fun a b => a.1 < b.1) →
      l₂.Pairwise (fun a b => a.1 < b.1) → l₁ = l₂
  | [], l₂, hp, _, _ => (List.Perm.nil_eq hp)
  | a :: t₁, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := by
        have := hp.mem_iff.mp List.mem_cons_self
        rcases List.mem_cons.mp this with h | h
        · exact absurd h hne
        · exact h
      have hb : b ∈ t₁ := by
        have := hp.mem_iff.mpr List.mem_cons_self
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hne
        · exact h
      have := (List.pairwise_cons.mp h₁).1 b hb
      have := (List.pairwise_cons.mp h₂).1 a ha
      omega
    subst hab
    rw [eq_of_perm_keys_lt (hp.cons_inv) (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2]

theorem find?_key_of_mem {α : Type} {l : List (Nat × α)} (hd : (l.map (·.1)).Nodup)
    {x : Nat × α} (hx : x ∈ l) : l.find? (·.1 == x.1) = some x := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hy : y.1 ≠ x.1 := fun h => hd.1 (List.mem_map.mpr ⟨x, hx, h.symm⟩)
      simp [hy, ih hd.2 hx]

/-- **Decoder order is sorted order.** Visiting the indices `0, …, n - 1` and looking each
up in `C` (default `d`, which `F` drops) gives `C`'s entries sorted by index. -/
theorem filterMap_range_find {α β : Type} (n : Nat) (C : List (Nat × α)) (d : α)
    (F : Nat → α → Option β) (hnd : (C.map (·.1)).Nodup) (hlt : ∀ x ∈ C, x.1 < n)
    (hd : ∀ k, F k d = none) :
    (List.range n).filterMap (fun k => (F k (((C.find? (·.1 == k)).map (·.2)).getD d)).map (k, ·)) =
      sortByIdx (C.filterMap fun x => (F x.1 x.2).map (x.1, ·)) := by
  have hndR : ((C.filterMap fun x => (F x.1 x.2).map (x.1, ·)).map (·.1)).Nodup := by
    have : (C.filterMap fun x => (F x.1 x.2).map (x.1, ·)).map (·.1) =
        (C.filter fun x => (F x.1 x.2).isSome).map (·.1) := by
      clear hnd hlt
      induction C with
      | nil => rfl
      | cons x C ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases F x.1 x.2 <;> simp [ih]
    rw [this]
    exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
  have hL : ((List.range n).filterMap
      (fun k => (F k (((C.find? (·.1 == k)).map (·.2)).getD d)).map (k, ·))).Pairwise
      (fun a b => a.1 < b.1) := by
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_range)
    intro a b hab x hx y hy
    simp only [Option.map_eq_some_iff] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact hab
  refine eq_of_perm_keys_lt ?_ hL (sortByIdx_lt hndR)
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_ |>.trans (sortByIdx_perm _).symm
  · exact (List.Nodup.of_map _ (List.pairwise_map.mpr (hL.imp fun h => Nat.ne_of_lt h)))
  · exact List.Nodup.of_map _ hndR
  · rintro ⟨k, v⟩
    simp only [List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨k', hk', v', hv', rfl, rfl⟩
      cases hf : C.find? (·.1 == k') with
      | none => rw [hf] at hv'; simp [hd] at hv'
      | some x =>
        rw [hf] at hv'
        have hxk : x.1 = k' := by simpa using List.find?_some hf
        exact ⟨x, List.mem_of_find?_eq_some hf, v', by rw [hxk]; simpa using hv', hxk, rfl⟩
    · rintro ⟨x, hx, v', hv', rfl, rfl⟩
      refine ⟨x.1, hlt x hx, v', ?_, rfl, rfl⟩
      rw [find?_key_of_mem hnd hx]
      simpa using hv'

/-! ## The walk with code-metadata sections -/

theorem forIn_foldlM {α σ : Type} (l : List α) (g : σ → α → Except Error σ)
    (f : α → σ → Except Error (ForInStep σ))
    (hf : ∀ a s, f a s = g s a >>= fun s' => pure (ForInStep.yield s')) (s : σ) :
    forIn l s f = l.foldlM g s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.foldlM_cons]
    cases g s a with
    | error e => rfl
    | ok s' => exact ih s'

/-- `InvC` with the kept code-metadata sections `Hs`. -/
structure InvCH (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray)
    (N : Names) (TF : List (UInt8 × String)) (Hs : List (String × Nat × ByteArray)) (a : Acc) :
    Prop where
  m : a.m = M
  groups : a.groups = G
  dataCount : a.dataCount = dc
  bodies : a.bodies.map (·.2) = B
  names : a.names = N
  tf : a.targetFeatures = TF
  hints : a.hintSections = Hs
  extras : a.extras = []
  outside : a.outside = []
  normalized : a.normalized = []

theorem decode_of_loopH (bs : List UInt8) (secs : List RawSection) (hs : splitModule bs = .ok secs)
    (a : Acc) (hloop : (secs.zipIdx 0).foldlM stepK {} = .ok a)
    (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray) (N : Names)
    (TF : List (UInt8 × String)) (Hs : List (String × Nat × ByteArray))
    (hinv : InvCH M G dc B N TF Hs a)
    (hfc : M.functions.length = B.length)
    (hdc : dc = if M.data.isEmpty then none else some M.data.length)
    (t : HintTable) (ht : readHintSections Hs = .ok t) (hto : t.outside = []) (htn : t.normalized = [])
    (codes : List Code) (cmeta : List (Nat × CodeMetadata))
    (hbodies : decodeBodies a t = .ok (codes, cmeta, []))
    (hlay : placementIssues (layOf secs) = []) :
    ∃ d, decodeModule ⟨bs.toArray⟩ = .ok d ∧ d.output.payload = { M with code := codes } ∧
      d.output.metadata = { names := N, targetFeatures := TF, code := cmeta } ∧
      d.output.encoding = { importGroups := G } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno⟩ := hinv
  have hlen : a.bodies.length = B.length := by rw [← hb, List.length_map]
  unfold decodeModule
  simp only [hs, ok_bind]
  rw [forIn_stepK, hloop]
  simp only [ok_bind, hm, hlen, hfc, hd, hdc]
  simp only [layOf] at hlay
  simp only [hh]
  rw [forIn_foldlM hintSectionNames (readHintStep Hs) _ (fun n r => ?_)]
  · rw [show hintSectionNames.foldlM (readHintStep Hs) {} = readHintSections Hs from rfl, ht]
    by_cases hde : M.data.isEmpty = true
    · simp only [hde, ↓reduceIte, beq_self_eq_true, ok_bind, hbodies]
      exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho, hto], by simp [hno, htn, hlay], hx⟩
    · have hne : M.data.length ≠ 0 := by simpa using hde
      simp only [hde, ↓reduceIte, beq_self_eq_true, ok_bind, hbodies, Bool.false_eq_true, hne]
      exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho, hto], by simp [hno, htn, hlay], hx⟩
  · simp only [readHintStep]
    cases h : List.find? (fun x => x.1 == n) Hs with
    | none => simp
    | some y => obtain ⟨_, b, p⟩ := y; simp

/-! ### Code-metadata sections in the walk -/

/-- The decoder's step on a code-metadata section, before the code section and on a name not
yet seen: it keeps the section. -/
theorem custom_hint (a : Acc) (k : Nat) (s : RawSection) {n : String} {base : Nat} {p : ByteArray}
    (hc : customName s = .ok (n, base, p)) (hn : n ∈ hintSectionNames)
    (hr : a.lastRank.any (fun x => decide (x ≥ 11)) = false)
    (hd : a.hintSections.any (·.1 == n) = false) :
    a.custom k s = .ok { a with hintSections := a.hintSections ++ [(n, base, p)] } := by
  have e₁ : (n == "name") = false := by
    simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  have e₂ : (n == "target_features") = false := by
    simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  have e₃ : hintSectionNames.contains n = true := List.elem_eq_true_of_mem hn
  simp only [Acc.custom, hc, except_ok_bind, e₁, e₂, e₃, hr, hd, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The kept code-metadata sections after the writer's sections for the names `ds`: one per
name with entries, in order, each with the writer's content. -/
def HSpec (L : CodeHints) (ds : List String) (Hs : List (String × Nat × ByteArray)) : Prop :=
  Hs.map (·.1) = ds.filter (fun n => !(codeHintSection L n).isEmpty) ∧
  ∀ x ∈ Hs, ∃ o : Out, (hintSectionContent (codeHintSection L x.1)).run {} = .ok ((), o) ∧
    x.2.2 = ⟨o.bytes⟩

theorem Runs.exists {ι : Type} {L : List (Nat × List UInt8)} {R : ι → Prop} {P Q : ι → Acc → Prop}
    (h : ∀ x, R x → Runs L (P x) (Q x)) :
    Runs L (fun a => ∃ x, R x ∧ P x a) (fun a => ∃ x, R x ∧ Q x a) := by
  intro r hr a ⟨x, hx, ha⟩
  obtain ⟨a', e, q⟩ := h x hx r hr a ha
  exact ⟨a', e, x, hx, q⟩

theorem RunsK.exists {ι : Type} {L : List (Nat × List UInt8)} {R : ι → Prop} {P Q : ι → Acc → Prop}
    (h : ∀ x, R x → RunsK L (P x) (Q x)) :
    RunsK L (fun a => ∃ x, R x ∧ P x a) (fun a => ∃ x, R x ∧ Q x a) := by
  intro r hr k a ⟨x, hx, ha⟩
  obtain ⟨a', e, q⟩ := h x hx r hr k a ha
  exact ⟨a', e, x, hx, q⟩

theorem runs_hints (L : CodeHints) (M : Module) (G : List ImportGroup) (dc : Option Nat)
    (B : List ByteArray) (P : String → List UInt8) :
    ∀ (ns done : List String), (∀ n ∈ ns, n ∈ hintSectionNames) → (done ++ ns).Nodup →
    (∀ n ∈ ns, (codeHintSection L n).isEmpty = false → ∃ (bn : List UInt8) (o : Out), Reads name bn n ∧
      (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o) ∧
      P n = bn ++ o.bytes.toList) →
    RunsK (ns.flatMap fun n => opt (codeHintSection L n).isEmpty (0, P n))
      (fun a => ∃ Hs, HSpec L done Hs ∧ Inv M G Hs dc B 11 a)
      (fun a => ∃ Hs, HSpec L (done ++ ns) Hs ∧ Inv M G Hs dc B 11 a)
  | [], done, _, _, _ => RunsK.nil fun a ha => by simpa using ha
  | n :: ns, done, hns, hnd, hP => by
    rw [List.flatMap_cons]
    have hnd' : ((done ++ [n]) ++ ns).Nodup := by simpa using hnd
    have ih := runs_hints L M G dc B P ns (done ++ [n])
      (fun m hm => hns m (List.mem_cons_of_mem _ hm)) hnd'
      (fun m hm => hP m (List.mem_cons_of_mem _ hm))
    rw [show done ++ n :: ns = (done ++ [n]) ++ ns by simp]
    refine RunsK.append ?_ ih
    have hnn : n ∉ done := by
      intro h; exact (List.nodup_append.mp hnd).2.2 n h n List.mem_cons_self rfl
    refine RunsK.opt (fun hc a ⟨Hs, ⟨h1, h2⟩, ha⟩ => ⟨Hs, ⟨?_, h2⟩, ha⟩)
      (fun hc a s k ⟨Hs, ⟨h1, h2⟩, ha⟩ hid hpl => ?_)
    · rw [h1, List.filter_append]; simp [hc]
    · obtain ⟨bn, o, hrn, ho, hPn⟩ := hP n List.mem_cons_self hc
      have hcn := customName_of hrn (hPn ▸ hpl)
      have hany : a.hintSections.any (·.1 == n) = false := by
        rw [ha.hints]
        apply Bool.eq_false_iff.mpr
        intro hh
        obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hh
        have : x.1 ∈ Hs.map (·.1) := List.mem_map_of_mem hx
        rw [h1] at this
        exact hnn ((beq_iff_eq.mp hxn) ▸ (List.mem_filter.mp this).1)
      refine ⟨_, custom_hint a k s hcn (hns n List.mem_cons_self)
        (any_ge_false ha.rank (Nat.le_refl 11)) hany,
        Hs ++ [(n, s.payloadOffset + bn.length, ⟨o.bytes.toList.toArray⟩)], ⟨?_, ?_⟩, ?_⟩
      · rw [List.map_append, h1, List.filter_append]; simp [hc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h2 x hx
        · rw [List.mem_singleton.mp hx]
          exact ⟨o, ho, by simp⟩
      · obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, hout, hno, hr, hnr, htr⟩ := ha
        exact ⟨hm, hg, hd, hb, hn, htf, by simp [hh], hx, hout, hno, hr, hnr, htr⟩

theorem Inv.toCH {M : Module} {G : List ImportGroup} {Hs : List (String × Nat × ByteArray)}
    {dc : Option Nat} {B : List ByteArray} {r : Nat} {a : Acc} (h : Inv M G Hs dc B r a) :
    InvCH M G dc B {} [] Hs a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false :=
  ⟨⟨h.m, h.groups, h.dataCount, h.bodies, h.names, h.tf, h.hints, h.extras, h.outside,
    h.normalized⟩, h.nameRead, h.tfRead⟩

theorem runs_tfH {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {Hs : List (String × Nat × ByteArray)}
    (tf : List (UInt8 × String)) {bn bT : List UInt8} (hn : Reads name bn "target_features")
    (hr : Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bT tf) :
    RunsK (opt tf.isEmpty (0, bn ++ bT))
      (fun a => InvCH M G dc B {} [] Hs a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false)
      (fun a => InvCH M G dc B {} tf Hs a ∧ a.nameRead = false) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [List.isEmpty_iff.mp hc]; exact ⟨ha.1, ha.2.1⟩
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr, htr⟩ := ha
    refine ⟨_, custom_targetFeatures a k s (customName_of hn hpl) hr, ?_, hnr⟩
    exact ⟨hm, hg, hd, hb, hnm, by simp [htf], hh, hx, ho, by simp [hno, htr]⟩

theorem runs_nameH {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {Hs : List (String × Nat × ByteArray)}
    {TF : List (UInt8 × String)} {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) {bn : List UInt8} (hn : Reads name bn "name") :
    RunsK (opt no.bytes.isEmpty (0, bn ++ no.bytes.toList))
      (fun a => InvCH M G dc B {} TF Hs a ∧ a.nameRead = false)
      (InvCH M G dc B (Norm.names n labels) TF Hs) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [names_of_empty h hc]; exact ha.1
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr⟩ := ha
    refine ⟨_, NamePayload.custom_name h a k s (customName_of hn hpl) hnr, ?_⟩
    exact ⟨hm, hg, hd, hb, rfl, htf, hh, hx, ho, hno⟩

/-! ### Placement with code-metadata sections -/

theorem cls_zipIdx {α : Type} (K1 HL K2 T : List α) {e : α} {k : Nat}
    (h : (e, k) ∈ (K1 ++ HL ++ K2 ++ T).zipIdx 0) :
    (k < K1.length ∧ e ∈ K1) ∨
    (∃ j, ∃ hj : j < HL.length, k = K1.length + j ∧ e = HL[j]) ∨
    (K1.length + HL.length ≤ k ∧ k < K1.length + HL.length + K2.length ∧ e ∈ K2) ∨
    (∃ j, ∃ hj : j < T.length, k = K1.length + HL.length + K2.length + j ∧ e = T[j]) := by
  simp only [List.zipIdx_append, List.mem_append, Nat.zero_add, List.length_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨-, h2, h3⟩ := List.mem_zipIdx h
    exact Or.inl ⟨by omega, h3 ▸ List.getElem_mem _⟩
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
    exact Or.inr (Or.inl ⟨k - K1.length, by omega, by omega, h3⟩)
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
    exact Or.inr (Or.inr (Or.inl ⟨h1, by omega, h3 ▸ List.getElem_mem _⟩))
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
    exact Or.inr (Or.inr (Or.inr ⟨k - (K1.length + HL.length + K2.length), by omega, by omega, h3⟩))

theorem hintNames_ordered :
    hintSectionNames.Pairwise fun a b =>
      (hintSectionNames.idxOf? a).getD 0 < (hintSectionNames.idxOf? b).getD 0 := by
  decide

theorem placement_hints (K1 HL K2 : List (Nat × Option String × Nat)) (ns : List String)
    (hK1 : ∀ x ∈ K1, x.1 ≠ 0 ∧ x.2.1 = none ∧ ∀ r, sectionRank x.1 = some r → r ≤ 10)
    (hK2 : ∀ x ∈ K2, x.1 ≠ 0 ∧ x.2.1 = none ∧ ∀ r, sectionRank x.1 = some r → 11 ≤ r)
    (hns : ns.Sublist hintSectionNames)
    (hHL : HL.map (fun x => (x.1, x.2.1)) = ns.map (fun n => (0, some n)))
    (c₁ c₂ : Bool) (o₁ o₂ : Nat) :
    placementIssues (K1 ++ HL ++ K2 ++
      (opt c₁ (0, some "target_features", o₁) ++ opt c₂ (0, some "name", o₂))) = [] := by
  have hlen : HL.length = ns.length := by simpa using congrArg List.length hHL
  have hHLj : ∀ j (hj : j < HL.length), HL[j].1 = 0 ∧ HL[j].2.1 = some (ns[j]'(hlen ▸ hj)) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hHL
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj : j < ns.length), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at this
    exact this
  have hnsN : ∀ j (hj : j < ns.length), ns[j] ∈ hintSectionNames := fun j hj =>
    hns.subset (List.getElem_mem hj)
  have hpw := hintNames_ordered.sublist hns
  set T := opt c₁ (0, some "target_features", o₁) ++ opt c₂ (0, some "name", o₂) with hT
  have hTm : ∀ x ∈ T, x = (0, some "target_features", o₁) ∨ x = (0, some "name", o₂) := by
    intro x hx; rw [hT] at hx; cases c₁ <;> cases c₂ <;> simp [opt] at hx <;> simp [hx]
  have hT0 : ∀ x ∈ T, x.1 = 0 := by
    intro x hx; rcases hTm x hx with rfl | rfl <;> rfl
  -- the facts the checks need, by position
  have cl := fun {e} {k} (h : (e, k) ∈ (K1 ++ HL ++ K2 ++ T).zipIdx 0) => cls_zipIdx K1 HL K2 T h
  -- ranks before a hint section are at most 10, after it at least 11
  have hbefore : ∀ j, j < HL.length → ∀ y ∈ (K1 ++ HL ++ K2 ++ T).zipIdx, y.2 < K1.length + j →
      y.1.1 ≠ 0 → ∀ r, sectionRank y.1.1 = some r → r ≤ 10 := by
    rintro j hj ⟨e, k'⟩ hy hk hid r hr
    rcases cl hy with ⟨-, he⟩ | ⟨j', hj', rfl, rfl⟩ | ⟨h1, -, -⟩ | ⟨j', hj', rfl, rfl⟩
    · exact (hK1 e he).2.2 r hr
    · exact absurd (hHLj j' hj').1 hid
    · simp at hk; omega
    · exact absurd (hT0 _ (List.getElem_mem _)) hid
  have hafter : ∀ k0, K1.length ≤ k0 → ∀ y ∈ (K1 ++ HL ++ K2 ++ T).zipIdx, k0 < y.2 →
      y.1.1 ≠ 0 → ∀ r, sectionRank y.1.1 = some r → 11 ≤ r := by
    rintro k0 hk0 ⟨e, k'⟩ hy hk hid r hr
    rcases cl hy with ⟨h1, -⟩ | ⟨j', hj', rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨j', hj', rfl, rfl⟩
    · simp at hk; omega
    · exact absurd (hHLj j' hj').1 hid
    · exact (hK2 e he).2.2 r hr
    · exact absurd (hT0 _ (List.getElem_mem _)) hid
  generalize hS : K1 ++ HL ++ K2 ++ T = S at cl hbefore hafter
  unfold placementIssues
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨⟨id, n, off⟩, k⟩ hy
  simp only
  by_cases hid : id = 0
  · subst hid
    rcases cl hy with ⟨-, he⟩ | ⟨j, hj, rfl, he⟩ | ⟨-, -, he⟩ | ⟨j, hj, rfl, he⟩
    · exact absurd rfl (hK1 _ he).1
    · have hn := (hHLj j hj).2
      rw [← he] at hn
      simp only at hn
      subst hn
      have hmem := hnsN j (hlen ▸ hj)
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      split
      · rename_i heq; rw [Option.some.inj heq] at hmem; exact absurd hmem (by decide)
      · rename_i heq; rw [Option.some.inj heq] at hmem; exact absurd hmem (by decide)
      · rename_i m _ heq
        simp only [Option.some.injEq] at heq
        subst heq
        split
        · rfl
        · rename_i i hi
          split
          · rfl
          rename_i hc
          refine absurd ?_ hc
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro r hr
            obtain ⟨y, hy', hfy⟩ := List.mem_filterMap.mp hr
            obtain ⟨hyS, hyk⟩ := List.mem_filter.mp hy'
            simp only [decide_eq_true_eq] at hyk
            split at hfy
            · cases hfy
            · rename_i hid'
              exact hbefore j hj y hyS hyk hid' r hfy
          · intro r hr
            obtain ⟨y, hy', hfy⟩ := List.mem_filterMap.mp hr
            obtain ⟨hyS, hyk⟩ := List.mem_filter.mp hy'
            simp only [decide_eq_true_eq] at hyk
            split at hfy
            · cases hfy
            · rename_i hid'
              exact hafter (K1.length + j) (by omega) y hyS hyk hid' r hfy
          · rintro ⟨i', k'⟩ hx
            obtain ⟨⟨⟨id', n', off'⟩, k''⟩, hyS, hfy⟩ := List.mem_filterMap.mp hx
            simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hfy
            obtain ⟨m', hn', i'', hi', rfl, rfl⟩ := hfy
            simp only at hn' ⊢
            subst hn'
            rcases cl hyS with ⟨-, he'⟩ | ⟨j', hj', rfl, he'⟩ | ⟨-, -, he'⟩ | ⟨j', hj', -, he'⟩
            · exact absurd (hK1 _ he').2.1 (by simp)
            · have hn2 := (hHLj j' hj').2
              rw [← he'] at hn2
              simp only [Option.some.injEq] at hn2
              subst hn2
              have hpij : ∀ a b (ha : a < ns.length) (hb : b < ns.length), a < b →
                  (hintSectionNames.idxOf? ns[a]).getD 0 < (hintSectionNames.idxOf? ns[b]).getD 0 :=
                fun a b ha hb hab => List.pairwise_iff_getElem.mp hpw a b ha hb hab
              constructor
              · intro hlt
                rcases Nat.lt_trichotomy j' j with h | rfl | h
                · omega
                · rw [hi] at hi'; cases hi'; omega
                · have := hpij j j' (hlen ▸ hj) (hlen ▸ hj') h; rw [hi, hi'] at this; simp at this; omega
              · intro hlt
                rcases Nat.lt_trichotomy j' j with h | rfl | h
                · have := hpij j' j (hlen ▸ hj') (hlen ▸ hj) h; rw [hi, hi'] at this; simp at this; omega
                · rw [hi] at hi'; cases hi'; omega
                · omega
            · exact absurd (hK2 _ he').2.1 (by simp)
            · rcases hTm _ (he' ▸ List.getElem_mem _) with h | h <;>
                (simp only [Prod.mk.injEq, Option.some.injEq] at h
                 replace h := h.2.1
                 have : hintSectionNames.idxOf? m' = none := by subst h; decide
                 rw [this] at hi'; cases hi')
      · rfl
    · exact absurd rfl (hK2 _ he).1
    · have hSl : S.length = K1.length + HL.length + K2.length + T.length := by
        rw [← hS]; simp [Nat.add_assoc]
      have hTtf' : ∀ j', T[j']? = some (0, some "target_features", o₁) → j' = 0 := by
        intro j' e; rw [hT] at e
        cases c₁ <;> cases c₂ <;> rcases j' with _ | _ | j' <;> simp [opt] at e ⊢
      have hTnm' : ∀ j', T[j']? = some (0, some "name", o₂) → j' + 1 = T.length := by
        intro j' e; rw [hT] at e ⊢
        cases c₁ <;> cases c₂ <;> rcases j' with _ | _ | j' <;> simp [opt] at e ⊢
      have hTtf : ∀ j' (h : j' < T.length), T[j'] = (0, some "target_features", o₁) → j' = 0 :=
        fun j' h e => hTtf' j' (by rw [List.getElem?_eq_getElem h, e])
      have hTnm : ∀ j' (h : j' < T.length), T[j'] = (0, some "name", o₂) → j' + 1 = T.length :=
        fun j' h e => hTnm' j' (by rw [List.getElem?_eq_getElem h, e])
      rcases hTm _ (he ▸ List.getElem_mem _) with h | h
      · -- `target_features`
        have hj0 := hTtf j hj (he ▸ h)
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have hafterT : ∀ y ∈ S.zipIdx, K1.length + HL.length + K2.length + j < y.2 →
            y.1 = (0, some "name", o₂) := by
          rintro ⟨e', k'⟩ hy' hk'
          simp only at hk' ⊢
          rcases cl hy' with ⟨h1, -⟩ | ⟨j', hj', rfl, -⟩ | ⟨-, h2, -⟩ | ⟨j', hj', rfl, he'⟩
          · omega
          · omega
          · omega
          · rcases hTm _ (he' ▸ List.getElem_mem _) with h' | h'
            · have := hTtf j' hj' (he' ▸ h'); omega
            · exact h'
        split
        · rfl
        rename_i hc
        refine absurd ?_ hc
        simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, List.filterMap_eq_nil_iff]
        refine ⟨fun y hy' => ?_, fun y hy' => ?_⟩
        · obtain ⟨hyS, hyk⟩ := List.mem_filter.mp hy'
          simp only [decide_eq_true_eq] at hyk
          simp [hafterT y hyS hyk]
        · obtain ⟨hyS, hyk⟩ := List.mem_filter.mp hy'
          simp only [decide_eq_true_eq] at hyk
          simp [hafterT y hyS hyk]
      · -- `name`
        have hjl := hTnm j hj (he ▸ h)
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        have : K1.length + HL.length + K2.length + j + 1 = S.length := by rw [hSl]; omega
        simp [this]
  · simp [hid]

/-! ### The writer's code-metadata sections -/

theorem vec_ok {α : Type} {f : α → Enc Unit} {l : List α} {s : Out} {r : Unit × Out}
    (h : (Binary.vec f l).run s = .ok r) :
    l.length < 2 ^ 32 ∧ ∀ x ∈ l, ∃ s' r', (f x).run s' = .ok r' := by
  obtain ⟨_, s₁, h₁, h₂⟩ := bind_ok_left h
  exact ⟨u32_ok h₁, forM_ok_mem h₂⟩

/-- A run of the writer's section content succeeded: its entries fit. -/
theorem fits_of_hintContent_run {es : Binary.HintEntries} {s : Out} {r : Unit × Out}
    (h : (hintSectionContent es).run s = .ok r) : Fits.hintEntries es := by
  obtain ⟨hl, he⟩ := vec_ok h
  refine ⟨hl, fun e hm => ?_⟩
  obtain ⟨s', r', h'⟩ := he e hm
  obtain ⟨_, s₁, h₁, h₂⟩ := bind_ok_left h'
  obtain ⟨hl', he'⟩ := vec_ok h₂
  refine ⟨u32_ok h₁, hl', fun x hx => ?_⟩
  obtain ⟨s'', r'', h''⟩ := he' x hx
  obtain ⟨_, s₂, h₃, h₄⟩ := bind_ok_left h''
  obtain ⟨_, s₃, h₅, -⟩ := bind_ok_left h₄
  exact ⟨u32_ok h₃, u32_ok h₅⟩

/-- The payload `splitModule` sees for the writer's section `n`. -/
def hintPayload (L : CodeHints) (n : String) : List UInt8 :=
  match Binary.run (hintEnc n (codeHintSection L n)) with
  | .ok o => o.bytes.toList
  | .error _ => []

theorem mapM_hintSecs (L : CodeHints) :
    ∀ ns : List String, (∀ n ∈ ns, (codeHintSection L n).isEmpty = false →
      ∃ o, Binary.run (hintEnc n (codeHintSection L n)) = .ok o) →
    (ns.flatMap fun nm => opt (codeHintSection L nm).isEmpty (0, hintEnc nm (codeHintSection L nm))).mapM
        (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok (ns.flatMap fun n => opt (codeHintSection L n).isEmpty (0, hintPayload L n))
  | [], _ => rfl
  | n :: ns, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.mapM_append,
      mapM_hintSecs L ns (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    cases hc : (codeHintSection L n).isEmpty
    · obtain ⟨o, ho⟩ := h n List.mem_cons_self hc
      simp [opt, ho, hintPayload, Except.map, List.mapM_cons, List.mapM_nil]
      rfl
    · rfl

/-- The writer's section `n`, when written, reads back: its name, then its content. -/
theorem hintPayload_spec (L : CodeHints) {n : String} (hn : n ∈ hintSectionNames) {o : Out}
    (ho : Binary.run (hintEnc n (codeHintSection L n)) = .ok o) :
    Fits.hintEntries (codeHintSection L n) ∧ ∃ (bn : List UInt8) (o' : Out), Reads name bn n ∧
      (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o') ∧
      hintPayload L n = bn ++ o'.bytes.toList := by
  have hrun : ∃ r, (hintEnc n (codeHintSection L n)).run {} = .ok r := by
    simp only [Binary.run] at ho
    cases h : (hintEnc n (codeHintSection L n)).run {} with
    | error e => rw [h] at ho; cases ho
    | ok r => exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hrun
  obtain ⟨_, s₁, -, h₂⟩ := bind_ok_left hr
  have hf := fits_of_hintContent_run h₂
  obtain ⟨bs, eb, -⟩ := rb_hintSection _ hf
  have hnb : n.utf8ByteSize < 2 ^ 32 := by
    simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨bn, en, rn⟩ := rb_name n hnb
  have e := run_of_emits (emits_seq en eb)
  have : Binary.run (hintEnc n (codeHintSection L n)) = .ok { bytes := (bn ++ bs).toArray } := e
  rw [this] at ho
  cases ho
  refine ⟨hf, bn, { bytes := bs.toArray }, rn, by simpa using eb {}, ?_⟩
  simp [hintPayload, this]

/-! ### The writer's code hints -/

/-- The writer's `CodeHints` for function base `base`, metadata `cmd` and bodies `outs`. -/
def LW (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out) : CodeHints :=
  outs.zipIdx.map fun x => (base + x.2, x.1.hints.toList, (cmd x.2).priority)

theorem writerCodeHints_indexedOf (m : Module) (md : Metadata) (outs : List Out) :
    writerCodeHints (indexedOf m md outs) = LW m.numFuncImports (cmdOf md) outs := by
  simp only [writerCodeHints, indexedOf, LW, List.map_map]
  rfl

theorem LW_keys (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out) :
    (LW base cmd outs).map (·.1) = List.range' base outs.length := by
  apply List.ext_getElem
  · simp [LW]
  · intro i h₁ h₂; simp [LW]

theorem LW_nodup (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out) :
    ((LW base cmd outs).map (·.1)).Nodup := by
  rw [LW_keys]; exact List.nodup_range'

theorem mem_LW {base : Nat} {cmd : Nat → CodeMetadata} {outs : List Out}
    {x : Nat × List (Nat × Hints Nat) × Option Priority} :
    x ∈ LW base cmd outs ↔
      ∃ k, ∃ hk : k < outs.length, x = (base + k, outs[k].hints.toList, (cmd k).priority) := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_zipIdx] at hi
    exact ⟨i, hi, by simp⟩
  · rintro ⟨k, hk, rfl⟩
    exact List.mem_map.mpr ⟨(outs[k], k), List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩,
      rfl⟩

theorem filterMap_filter_key {α β : Type} (l : List α) (key : α → Nat) (N : Nat)
    (f : α → Option (Nat × β)) (hk : ∀ x y, f x = some y → y.1 = key x)
    (h : ∀ y ∈ l.filterMap f, y.1 < N) :
    (l.filter fun x => decide (key x < N)).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filter_cons]
    have ih' := ih fun y hy => h y (by
      simp only [List.filterMap_cons]; split <;> simp_all)
    by_cases hx : key x < N
    · simp [hx, List.filterMap_cons, ih']
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih', List.filterMap_cons]
      cases hf : f x with
      | none => rfl
      | some y =>
        have := h y (by simp [hf])
        rw [hk x y hf] at this
        exact absurd this hx

/-- A hint that is not empty has a field, so some section of the writer carries it. -/
theorem hint_payload_of_ne {h : Hints Nat} (hne : h ≠ {}) :
    (Binary.branchPayload h).isSome ∨ (Binary.freqPayload h).isSome ∨
      (Binary.targetsPayload h).isSome := by
  obtain ⟨b, f, t⟩ := h
  cases b <;> cases f <;> cases t <;> simp_all [Binary.branchPayload, Binary.freqPayload,
    Binary.targetsPayload]

theorem mem_codeHintEntries_of {L : CodeHints} {g : Hints Nat → Option (List UInt8)}
    {x : Nat × List (Nat × Hints Nat) × Option Priority} (hx : x ∈ L)
    (hne : Binary.hintPayloads x.2.1 g ≠ []) :
    (x.1, Binary.hintPayloads x.2.1 g) ∈ codeHintEntries L g := by
  refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
  obtain ⟨fi, hs, pr⟩ := x
  simp only at hne ⊢

theorem hintPayloads_ne_nil {hs : List (Nat × Hints Nat)} {g : Hints Nat → Option (List UInt8)}
    {y : Nat × Hints Nat} (hy : y ∈ hs) (hg : (g y.2).isSome) : Binary.hintPayloads hs g ≠ [] := by
  intro h
  simp only [Binary.hintPayloads, List.filterMap_eq_nil_iff] at h
  have := h y hy
  cases hgy : g y.2 with
  | none => rw [hgy] at hg; cases hg
  | some p => simp [hgy] at this

/-- A function whose index does not fit a `u32` gets no hint and no priority from a writer
that succeeded. -/
theorem big_no_hints {L : CodeHints}
    (hsec : ∀ n ∈ hintSectionNames, ∀ e ∈ codeHintSection L n, e.1 < 2 ^ 32)
    {x : Nat × List (Nat × Hints Nat) × Option Priority} (hx : x ∈ L) (hbig : ¬ x.1 < 2 ^ 32)
    (hne : ∀ y ∈ x.2.1, y.2 ≠ {}) : x.2.1 = [] ∧ x.2.2 = none := by
  constructor
  · cases hl : x.2.1 with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ x.2.1 := hl ▸ List.mem_cons_self
      exfalso
      rcases hint_payload_of_ne (hne y hy) with hp | hp | hp
      · exact hbig (hsec "metadata.code.branch_hint" (by simp [hintSectionNames]) _
          (mem_codeHintEntries_of hx (hintPayloads_ne_nil hy hp)))
      · exact hbig (hsec "metadata.code.instr_freq" (by simp [hintSectionNames]) _
          (mem_codeHintEntries_of hx (hintPayloads_ne_nil hy hp)))
      · exact hbig (hsec "metadata.code.call_targets" (by simp [hintSectionNames]) _
          (mem_codeHintEntries_of hx (hintPayloads_ne_nil hy hp)))
  · cases hp : x.2.2 with
    | none => rfl
    | some p =>
      exfalso
      refine hbig (hsec "metadata.code.compilation_priority" (by simp [hintSectionNames])
        (x.1, [(0, Binary.priorityPayload p)]) ?_)
      exact List.mem_filterMap.mpr ⟨x, hx, by simp [hp]⟩

theorem codeHintSection_filter (L : CodeHints)
    (hsec : ∀ n ∈ hintSectionNames, ∀ e ∈ codeHintSection L n, e.1 < 2 ^ 32)
    {n : String} (hn : n ∈ hintSectionNames) :
    codeHintSection (L.filter fun x => decide (x.1 < 2 ^ 32)) n = codeHintSection L n := by
  have hk : ∀ (g : Hints Nat → Option (List UInt8)) (x : Nat × List (Nat × Hints Nat) × Option Priority) y,
      (match Binary.hintPayloads x.2.1 g with
        | [] => none
        | l => some (x.1, l)) = some y → y.1 = x.1 := by
    intro g x y h; split at h
    · cases h
    · cases h; rfl
  have hsec' := hsec n hn
  simp only [hintSectionNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> simp only [codeHintSection] at hsec' ⊢
  · exact filterMap_filter_key L (·.1) _ _ (hk _) hsec'
  · exact filterMap_filter_key L (·.1) _ _ (hk _) hsec'
  · exact filterMap_filter_key L (·.1) _ _ (hk _) hsec'
  · refine filterMap_filter_key L (·.1) _ _ (fun x y h => ?_) hsec'
    cases hp : x.2.2 with
    | none => simp [hp] at h
    | some p => simp [hp] at h; rw [← h]

/-- The writer's hints for the functions whose index fits a `u32`: the others carry nothing
(`big_no_hints`). -/
def LF (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out) : CodeHints :=
  (LW base cmd outs).filter fun x => decide (x.1 < 2 ^ 32)

theorem LW_filter_nodup (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out) :
    ((LF base cmd outs).map (·.1)).Nodup :=
  (LW_nodup base cmd outs).sublist (List.filter_sublist.map _)

/-- What the filtered writer hints say about the body at position `k`: its hints and its
priority. -/
theorem LW_filter_at (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out)
    (hsec : ∀ n ∈ hintSectionNames, ∀ e ∈ codeHintSection (LW base cmd outs) n, e.1 < 2 ^ 32)
    {k : Nat} (hk : k < outs.length) (hne : ∀ y ∈ outs[k].hints.toList, y.2 ≠ {}) :
    ((LF base cmd outs).hintsOf (base + k)).filter
        (·.2 != {}) = outs[k].hints.toList ∧
      (LF base cmd outs).priorityOf (base + k) =
        (cmd k).priority := by
  have hx : (base + k, outs[k].hints.toList, (cmd k).priority) ∈ LW base cmd outs :=
    mem_LW.mpr ⟨k, hk, rfl⟩
  have hfilt : outs[k].hints.toList.filter (·.2 != {}) = outs[k].hints.toList :=
    List.filter_eq_self.mpr fun y hy => by simpa using hne y hy
  by_cases hb : base + k < 2 ^ 32
  · have hx' : (base + k, outs[k].hints.toList, (cmd k).priority) ∈
        (LF base cmd outs) :=
      List.mem_filter.mpr ⟨hx, by simpa using hb⟩
    have hf := find?_key_of_mem (LW_filter_nodup base cmd outs) hx'
    simp only at hf
    simp [CodeHints.hintsOf, CodeHints.priorityOf, hf, hfilt]
  · obtain ⟨h1, h2⟩ := big_no_hints hsec hx hb hne
    simp only at h1 h2
    have hnot : base + k ∉ (LF base cmd outs).map (·.1) := by
      intro hm
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
      have := (List.mem_filter.mp hy).2
      simp only [decide_eq_true_eq] at this
      exact hb (hye ▸ this)
    have hfn : (LF base cmd outs).find?
        (·.1 == base + k) = none := by
      simp only [List.find?_eq_none, beq_iff_eq]
      intro y hy e; exact hnot (e ▸ List.mem_map_of_mem hy)
    refine ⟨by rw [CodeHints.hintsOf_none hnot, h1]; rfl, ?_⟩
    simp [CodeHints.priorityOf, hfn, h2]

theorem length_le_of_sorted {l : List (Nat × Hints Nat)} {N : Nat}
    (hs : l.Pairwise fun a b => a.1 < b.1) (hb : ∀ x ∈ l, x.1 < N) : l.length ≤ N := by
  have hnd : (l.map (·.1)).Nodup := (List.pairwise_map.2 hs).imp Nat.ne_of_lt
  have hsub : l.map (·.1) ⊆ List.range N := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (hb x hx)
  simpa using (hnd.subperm hsub).length_le

theorem fits_LF (base : Nat) (cmd : Nat → CodeMetadata) (outs : List Out)
    (hlen : outs.length < 2 ^ 32)
    (hbody : ∀ k (hk : k < outs.length), OffSorted outs[k].hints.toList ∧
      (∀ y ∈ outs[k].hints.toList, y.1 < outs[k].bytes.size) ∧ outs[k].bytes.size < 2 ^ 32 ∧
      ∀ y ∈ outs[k].hints.toList, Fits.hints y.2)
    (hpr : ∀ k, k < outs.length → ∀ p, (cmd k).priority = some p →
      p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32) :
    Fits.codeHints (LF base cmd outs) := by
  refine ⟨LW_filter_nodup base cmd outs, ?_, fun x hx => ?_⟩
  · refine Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_
    simpa [LW] using hlen
  · obtain ⟨hxL, hx32⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at hx32
    obtain ⟨k, hk, rfl⟩ := mem_LW.mp hxL
    obtain ⟨hs, hlt, hsz, hfh⟩ := hbody k hk
    refine ⟨hx32, hs, ?_, fun y hy => ⟨by have := hlt y hy; omega, hfh y hy⟩, hpr k hk⟩
    exact Nat.lt_of_le_of_lt (length_le_of_sorted hs hlt) hsz

/-! ### The decoded code metadata -/

theorem zipIdx_map_zipIdx {α β : Type} (ψ : α × Nat → β) :
    ∀ (l : List α) (k : Nat), ((l.zipIdx k).map ψ).zipIdx k = (l.zipIdx k).map fun x => (ψ x, x.2)
  | [], _ => rfl
  | a :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.zipIdx_cons, zipIdx_map_zipIdx ψ l (k + 1)]
    rfl

theorem filterMap_zipIdx_snd {α β : Type} (G : Nat → Option β) (l : List α) :
    l.zipIdx.filterMap (fun x => G x.2) = (List.range l.length).filterMap G := by
  have := List.filterMap_map (f := Prod.snd) (g := G) (l := l.zipIdx)
  rw [List.zipIdx_map_snd, ← List.range_eq_range'] at this
  exact this.symm

/-- The metadata of one body as `decodeBodies` records it, from the writer's metadata `cm`. -/
def metaOf (cm : CodeMetadata) : Option CodeMetadata :=
  if (sortByIdx cm.hints).isEmpty && cm.priority.isNone then none
  else some { hints := sortByIdx cm.hints, priority := cm.priority }

theorem cmeta_eq (md : Metadata) (codes : List Code) (base : Nat) (t : HintTable)
    (hpr : ∀ k, k < codes.length → tablePriority t (base + k) = (cmdOf md k).priority)
    (hnd : (md.code.map (·.1)).Nodup) (hlt : ∀ e ∈ md.code, e.1 < codes.length)
    (hne : ∀ e ∈ md.code, ∀ x ∈ e.2.hints, x.2 ≠ {})
    (hfreq : ∀ e ∈ md.code, ∀ x ∈ e.2.hints, ∀ v, x.2.freq = some v → v < 256) :
    (codes.zipIdx.map fun x => (x.1, sortByIdx (cmdOf md x.2).hints)).zipIdx.filterMap
        (metaEntry t base) = Norm.code md.code := by
  rw [zipIdx_map_zipIdx, List.filterMap_map]
  have h1 : codes.zipIdx.filterMap ((metaEntry t base) ∘ fun x =>
      ((x.1, sortByIdx (cmdOf md x.2).hints), x.2)) =
      codes.zipIdx.filterMap (fun x => (metaOf (cmdOf md x.2)).map (x.2, ·)) := by
    apply List.filterMap_congr
    rintro ⟨c, k⟩ hx
    have hk := (List.mem_zipIdx hx).2.1
    simp only [Nat.zero_add] at hk
    simp only [Function.comp_apply, metaEntry, hpr k hk, metaOf]
    split <;> simp_all
  rw [h1, filterMap_zipIdx_snd (fun k => (metaOf (cmdOf md k)).map (k, ·)) codes]
  have h2 := filterMap_range_find codes.length md.code {} (fun _ cm => metaOf cm) hnd hlt
    (fun k => by simp [metaOf, sortByIdx])
  simp only [cmdOf] at h2 ⊢
  rw [h2, Norm.code]
  congr 1
  apply List.filterMap_congr
  rintro ⟨k, cm⟩ hx
  have hf : cm.hints.filter (fun x => x.2 != {}) = cm.hints :=
    List.filter_eq_self.mpr fun y hy => by simpa using hne _ hx y hy
  have hm : cm.hints.map (fun x => (x.1, Norm.hints x.2)) = cm.hints := by
    conv => rhs; rw [← List.map_id cm.hints]
    apply List.map_congr_left
    rintro ⟨o, h⟩ hy
    simp only [Norm.hints, id]
    congr
    cases hfr : h.freq with
    | none => rfl
    | some v => simp [Nat.mod_eq_of_lt (hfreq _ hx _ hy v hfr)]
  simp only [metaOf]
  simp only [hf, hm]
  split <;> simp_all

/-! ### Section ids -/

theorem writerPre_ids (m : Module) (es : List Binary.ImportEntry) :
    ∀ p ∈ writerPre m es, p.1 ≠ 0 ∧ p.1 < 256 ∧ ∀ r, sectionRank p.1 = some r → r ≤ 10 := by
  intro p hp
  simp only [writerPre, List.mem_append] at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | (rw [mem_opt_fst h]; decide)
    | (cases hs : m.start <;> simp_all [sectionRank])

theorem writerPost_ids (m : Module) (bodies : List Out) :
    ∀ p ∈ writerPost m bodies, p.1 ≠ 0 ∧ p.1 < 256 ∧ ∀ r, sectionRank p.1 = some r → 11 ≤ r := by
  intro p hp
  simp only [writerPost, List.mem_append] at hp
  rcases hp with h | h <;> (rw [mem_opt_fst h]; decide)

theorem hintSecs_ids (L : CodeHints) : ∀ p ∈ hintSecs L, p.1 < 256 := by
  intro p hp
  simp only [hintSecs, List.mem_flatMap] at hp
  obtain ⟨n, -, hp⟩ := hp
  rw [mem_opt_fst hp]; decide

/-- The layout of the writer's code-metadata sections. -/
theorem layOf_hints (L : CodeHints) (P : String → List UInt8)
    (hP : ∀ n ∈ hintSectionNames, (codeHintSection L n).isEmpty = false →
      ∃ bn X, Reads name bn n ∧ P n = bn ++ X) :
    ∀ (ns : List String), (∀ n ∈ ns, n ∈ hintSectionNames) → ∀ (r : List RawSection),
      r.map idp = ns.flatMap (fun n => opt (codeHintSection L n).isEmpty (0, P n)) →
      (layOf r).map (fun x => (x.1, x.2.1)) =
        (ns.filter fun n => !(codeHintSection L n).isEmpty).map fun n => (0, some n)
  | [], _, r, hr => by simp at hr; subst hr; rfl
  | n :: ns, hns, r, hr => by
    rw [List.flatMap_cons] at hr
    obtain ⟨r₁, r₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp hr
    have ih := layOf_hints L P hP ns (fun m hm => hns m (List.mem_cons_of_mem _ hm)) r₂ e₂
    have : layOf (r₁ ++ r₂) = layOf r₁ ++ layOf r₂ := by simp [layOf]
    rw [this, List.map_append, ih, List.filter_cons]
    cases hc : (codeHintSection L n).isEmpty
    · obtain ⟨bn, X, hrn, hPn⟩ := hP n (hns n List.mem_cons_self) hc
      rw [hPn, hc] at e₁
      obtain ⟨o, ho⟩ := layOf_opt hrn e₁
      rw [ho]; simp [opt]
    · rw [hc] at e₁
      simp only [opt, ↓reduceIte, List.map_eq_nil_iff] at e₁
      subst e₁
      simp [layOf]

theorem forall2_of_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => .nil
  | a :: l₁, b :: l₂, hl, h => .cons (h 0 (by simp) (by simp))
      (forall2_of_getElem (by simpa using hl) fun i h₁ h₂ =>
        h (i + 1) (by simpa using h₁) (by simpa using h₂))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem cmdOf_cases (md : Metadata) (k : Nat) :
    cmdOf md k = {} ∨ ∃ e ∈ md.code, e.1 = k ∧ cmdOf md k = e.2 := by
  unfold cmdOf
  cases h : md.code.find? (·.1 == k) with
  | none => exact Or.inl rfl
  | some e =>
    exact Or.inr ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

/-! ## Module readback with code metadata -/

set_option maxHeartbeats 1000000 in
theorem decodeModule_outputBytes_code (o : Output) (hf : Fits.module o.payload)
    (hmd : (o.metadata.code.map (·.1)).Nodup)
    (hord : ∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup)
    (hne : ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints, x.2 ≠ {})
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
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨m, md, ⟨gs, labels⟩⟩ := o
  simp only at hmd hord hne hhint hpri hf hpos hcov ⊢
  -- the writer's run
  obtain ⟨r, hr, rfl⟩ : ∃ r, (Binary.output ⟨m, md, ⟨gs, labels⟩⟩).run {} =
      .ok ((), r) ∧ b = ⟨r.bytes⟩ := by
    simp only [Binary.outputBytes, Binary.run] at hb
    revert hb
    cases (Binary.output ⟨m, md, ⟨gs, labels⟩⟩).run {} with
    | error e => intro hb; cases hb
    | ok p => intro hb; cases hb; exact ⟨p.2, rfl, rfl⟩
  obtain ⟨es, himp, hsplit⟩ := output_importEntries hr
  simp only at himp hsplit
  obtain ⟨hidx, hatt⟩ := output_code_ok hr
  -- the metadata of each body
  have hcmd : ∀ k, ((cmdOf md k).hints.map (·.1)).Nodup ∧
      (∀ x ∈ (cmdOf md k).hints, x.2 ≠ {} ∧ Fits.hints x.2) ∧
      ∀ p, (cmdOf md k).priority = some p →
        p.compilation < 2 ^ 32 ∧ ∀ q, p.optimization = some q → q < 2 ^ 32 := by
    intro k
    rcases cmdOf_cases md k with h | ⟨e, he, -, h⟩
    · rw [h]; simp
    · rw [h]; exact ⟨hord e he, fun x hx => ⟨hne e he x hx, hhint e he x hx⟩, hpri e he⟩
  -- each body through the writer
  let P : Code × Nat → Out → Prop := fun x o => ∃ b' u,
    attachHints (cmdOf md x.2).hints x.1.body = .ok b' ∧
    (∀ s, (Binary.codeBody { x.1 with body := b' }).run s = .ok (o, s)) ∧
    (∀ off, decodeBodies.runLocals off ⟨o.bytes⟩ = .ok ((x.1.locals, true), u)) ∧
    OffSorted o.hints.toList ∧ (∀ y ∈ o.hints.toList, y.1 < o.bytes.size) ∧
    (∀ H : Array (Nat × Hints Nat), (∀ off, hintsAt off H.toList = hintsAt off o.hints.toList) →
      exprOf ((⟨o.bytes⟩ : ByteArray).extract u o.bytes.size) H u = .ok b') ∧
    detachHints b' = (x.1.body, sortByIdx (cmdOf md x.2).hints) ∧
    ∀ y ∈ o.hints.toList, y.2 ≠ {} ∧ Fits.hints y.2
  have hP : ∀ x ∈ m.code.zipIdx, ∃ o, P x o := by
    intro x hx
    have hc := hf.code x.1 (mem_of_mem_zipIdx (k := x.2) hx)
    have hhf := hintFree_list _ hc.2.2
    obtain ⟨b', ha⟩ := hatt x hx (hasHints_false hhf)
    obtain ⟨o, u, hrun, hloc, hs, hlt, hex⟩ := rb_codeBody_hints x.1 hc.1 hc.2.1 hc.2.2 ha
    have hdet := detach_attach_sortByIdx (hcmd x.2).1 hhf ha
    have hv := codeBody_hvals x.1 hc.1 hc.2.1 hc.2.2 ha hrun
    refine ⟨o, b', u, ha, hrun, hloc, hs, hlt, hex, hdet, fun y hy => ?_⟩
    have hy' : y.2 ∈ hvals o.hints.toList := List.mem_map_of_mem hy
    rw [hv, hdet] at hy'
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy'
    rw [← hzy]
    exact (hcmd x.2).2.1 z ((sortByIdx_perm _).mem_iff.mp hz)
  classical
  let g : Code × Nat → Out := fun x => if h : ∃ o, P x o then h.choose else {}
  have hg : ∀ x ∈ m.code.zipIdx, P x (g x) := by
    intro x hx
    have h := hP x hx
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  -- the writer's sections
  have hLW := writerCodeHints_indexedOf m md (m.code.zipIdx.map g)
  rw [output_eqH m md gs labels es himp hidx g (fun x hx => by
    obtain ⟨b', u, ha, hrun, -⟩ := hg x hx
    exact ⟨hasHints_false (hintFree_list _ (hf.code x.1 (mem_of_mem_zipIdx (k := x.2) hx)).2.2),
      b', ha, eq_pure_of_run hrun⟩), hLW] at hr
  generalize hL : LW m.numFuncImports (cmdOf md) (m.code.zipIdx.map g) = L at hr
  generalize houts : m.code.zipIdx.map g = outs at hr hL
  obtain ⟨no, hno⟩ : ∃ no, Binary.run (namePayload md.names labels) = .ok no := by
    obtain ⟨_, _, _, h⟩ := enc_bind_ok hr
    obtain ⟨_, _, _, h⟩ := enc_bind_ok h
    exact nameSection_ok h
  rw [nameSection_eq' hno] at hr
  have hr' : (Binary.bytes header >>= fun _ =>
      (writerPre m es ++ hintSecs L ++ writerPost m outs ++ tfSections md.targetFeatures ++
        nameSections no).forM fun p => Binary.sect p.1 p.2).run {} = .ok ((), r) := by
    rw [← hr, listForM_append]; rfl
  obtain ⟨qs, hq, hsplitM⟩ := splitModule_write _ (fun p hp => by
    simp only [List.mem_append] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact (writerPre_ids m es p hp).2.1
    · exact hintSecs_ids L p hp
    · exact (writerPost_ids m outs p hp).2.1
    · exact custom_ids p hp
    · exact custom_ids p hp) hr'
  have hmemq : ∀ p ∈ writerPre m es ++ hintSecs L ++ writerPost m outs ++
      tfSections md.targetFeatures ++ nameSections no, ∃ o, Binary.run p.2 = .ok o := by
    intro p hp
    obtain ⟨y, hy⟩ := mapM_ok_mem hq _ hp
    cases hrun : Binary.run p.2 with
    | error e => rw [hrun] at hy; cases hy
    | ok o => exact ⟨o, rfl⟩
  -- the bodies fit their `u32` sizes, since the writer succeeded
  have hbody : ∀ o ∈ outs, o.bytes.size < 2 ^ 32 := by
    intro o ho
    have hcne : m.code.isEmpty = false := by
      cases hc : m.code with
      | nil => rw [hc] at houts; rw [← houts] at ho; cases ho
      | cons _ _ => rfl
    obtain ⟨q, hq'⟩ := hmemq (10, Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) outs)
      (by simp [writerPost, opt, hcne])
    simp only [Binary.run] at hq'
    cases hrun : (Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) outs).run {} with
    | error e => rw [hrun] at hq'; cases hq'
    | ok q =>
      obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
      obtain ⟨s', r', h'⟩ := forM_ok_mem h₂ o ho
      obtain ⟨_, _, h₃, -⟩ := bind_ok_left h'
      exact u32_ok h₃
  -- the features fit, since the writer succeeded
  have htfb : md.targetFeatures.length < 2 ^ 32 ∧
      ∀ p ∈ md.targetFeatures, p.2.utf8ByteSize < 2 ^ 32 := by
    cases htf : md.targetFeatures.isEmpty
    · obtain ⟨q, hq'⟩ := hmemq (0, tfEnc md.targetFeatures) (by simp [tfSections, opt, htf])
      simp only [Binary.run] at hq'
      cases hrun : (tfEnc md.targetFeatures).run {} with
      | error e => rw [hrun] at hq'; cases hq'
      | ok q =>
        obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
        exact tf_bounds h₂
    · rw [List.isEmpty_iff.mp htf]; simp
  -- the code-metadata sections the writer wrote
  have hsecrun : ∀ n ∈ hintSectionNames, (codeHintSection L n).isEmpty = false →
      ∃ o, Binary.run (hintEnc n (codeHintSection L n)) = .ok o := fun n hn hc =>
    hmemq (0, hintEnc n (codeHintSection L n))
      (by simp only [hintSecs, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨n, hn, by simp [opt, hc]⟩))))
  have hsecspec : ∀ n ∈ hintSectionNames, (codeHintSection L n).isEmpty = false →
      Fits.hintEntries (codeHintSection L n) ∧ ∃ (bn : List UInt8) (o' : Out), Reads name bn n ∧
        (hintSectionContent (codeHintSection L n)).run {} = .ok ((), o') ∧
        hintPayload L n = bn ++ o'.bytes.toList := fun n hn hc =>
    hintPayload_spec L hn (hsecrun n hn hc).choose_spec
  have hsec : ∀ n ∈ hintSectionNames, ∀ e ∈ codeHintSection L n, e.1 < 2 ^ 32 := by
    intro n hn e he
    cases hc : (codeHintSection L n).isEmpty
    · exact ((hsecspec n hn hc).1.2 e he).1
    · rw [List.isEmpty_iff.mp hc] at he; cases he
  -- each section's payload: its bytes, read back
  obtain ⟨bT, eT, rT⟩ := rb_types m.types hf.types_len hf.types
  have nT := countNZ_of_vec hf.types_len
    (fun t ht => ⟨_, (rb_recType t (hf.types t ht)).choose_spec.1⟩) eT
  have hImpLen : es.length < 2 ^ 32 := Nat.lt_of_le_of_lt (split_length hsplit) hf.imports_len
  have hImp : ∀ e ∈ es, Fits.importEntry e :=
    split_fits hsplit hf.imports_len fun i hi => hf.imports i hi
  obtain ⟨bI, eI, rI⟩ := rb_importSection es hImpLen hImp
  have nI : m.imports.isEmpty = false → CountNZ bI := by
    intro hne
    refine countNZ_of_vec hImpLen
      (fun e he => ⟨_, (rb_importEntry e (hImp e he)).choose_spec.1⟩) eI ?_
    have := split_flatMap hsplit
    cases es with
    | nil => simp at this; rw [this] at hne; cases hne
    | cons _ _ => rfl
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
  obtain ⟨bTF, eTF, rTF⟩ := rb_targetFeatures md.targetFeatures htfb.1 htfb.2
  obtain ⟨bnT, enT, rnT⟩ := name_tf
  obtain ⟨bnN, enN, rnN⟩ := name_name
  -- the code section
  have hol : outs.length = m.code.length := by rw [← houts]; simp
  let bodies := outs.map fun o => o.bytes.toList
  have hbl : bodies.length < 2 ^ 32 := by simpa [bodies, hol] using hf.code_len
  have hbs : ∀ x ∈ bodies, x.length < 2 ^ 32 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    simpa using hbody o ho
  have eC : Emits (Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) outs)
      (uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) := by
    have := emits_vec_flat (f := fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList)
      (g := fun (o : Out) => uleb o.bytes.size ++ o.bytes.toList)
      (by simpa [hol] using hf.code_len)
      fun o ho => emits_seq (emits_u32 "body size" (hbody o ho)) (emits_bytes _)
    simpa [bodies, List.flatMap_map] using this
  -- the payloads `splitModule` returns
  let PK₁ : List (Nat × List UInt8) :=
    opt m.types.isEmpty (1, bT) ++ opt m.imports.isEmpty (2, bI) ++
    opt m.functions.isEmpty (3, bF) ++ opt m.tables.isEmpty (4, bTb) ++
    opt m.memories.isEmpty (5, bM) ++ opt m.tags.isEmpty (13, bTg) ++
    opt m.globals.isEmpty (6, bG) ++ opt m.exports.isEmpty (7, bE) ++
    (m.start.map fun (x : Nat) => (8, sleb x)).toList ++ opt m.elem.isEmpty (9, bEl) ++
    opt m.data.isEmpty (12, uleb m.data.length)
  let PH : List (Nat × List UInt8) := hintSectionNames.flatMap fun n =>
    opt (codeHintSection L n).isEmpty (0, hintPayload L n)
  let PK₂ : List (Nat × List UInt8) :=
    opt m.code.isEmpty (10, uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) ++
    opt m.data.isEmpty (11, bD)
  let PT : List (Nat × List UInt8) := opt md.targetFeatures.isEmpty (0, bnT ++ bTF)
  let PN : List (Nat × List UInt8) := opt no.bytes.isEmpty (0, bnN ++ no.bytes.toList)
  have hqK₁ : (writerPre m es).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok PK₁ := by
    simp only [writerPre, List.mapM_append, mapM_opt (run_of_emits eT),
      mapM_opt (run_of_emits eI), mapM_opt (run_of_emits eF), mapM_opt (run_of_emits eTb'),
      mapM_opt (run_of_emits eM), mapM_opt (run_of_emits eTg), mapM_opt (run_of_emits eG),
      mapM_opt (run_of_emits eE), mapM_start m.start hf.start, mapM_opt (run_of_emits eEl),
      mapM_opt (run_of_emits (emits_u32 "data count" hf.data_len)), ok_bind, except_pure]
    rfl
  have hqH : (hintSecs L).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PH := mapM_hintSecs L hintSectionNames hsecrun
  have hqK₂ : (writerPost m outs).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok PK₂ := by
    simp only [writerPost, List.mapM_append, mapM_opt (run_of_emits eC),
      mapM_opt (run_of_emits eD), ok_bind, except_pure]
    rfl
  have hqT : (tfSections md.targetFeatures).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok PT :=
    mapM_opt (run_of_emits (emits_seq enT eTF))
  have hqN : (nameSections no).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PN := mapM_opt (run_of_emits (emits_seq enN (emits_bytes no.bytes.toList)))
  have hq' : (writerPre m es ++ hintSecs L ++ writerPost m outs ++ tfSections md.targetFeatures ++
      nameSections no).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok (PK₁ ++ PH ++ PK₂ ++ PT ++ PN) := by
    rw [List.mapM_append, List.mapM_append, List.mapM_append, List.mapM_append, hqK₁, hqH, hqK₂,
      hqT, hqN]; rfl
  rw [hq'] at hq
  have hqs : PK₁ ++ PH ++ PK₂ ++ PT ++ PN = qs := Except.ok.inj hq
  rw [← hqs] at hsplitM
  obtain ⟨rs, hrs, hrsm⟩ : ∃ rs, splitModule r.bytes.toList = .ok rs ∧
      rs.map idp = PK₁ ++ PH ++ PK₂ ++ PT ++ PN := by
    revert hsplitM
    cases splitModule r.bytes.toList with
    | error e => intro h; cases h
    | ok rs => intro h; exact ⟨rs, rfl, (Except.ok.inj h)⟩
  have h0K₁ : ∀ x ∈ PK₁, x.1 ≠ 0 ∧ ∀ r, sectionRank x.1 = some r → r ≤ 10 := by
    intro x hx
    have h1 : x.1 ∈ (writerPre m es).map (·.1) := by
      rw [← mapM_fst hqK₁]; exact List.mem_map_of_mem hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
    rw [← hpe]
    exact ⟨(writerPre_ids m es p hp).1, (writerPre_ids m es p hp).2.2⟩
  have h0K₂ : ∀ x ∈ PK₂, x.1 ≠ 0 ∧ ∀ r, sectionRank x.1 = some r → 11 ≤ r := by
    intro x hx
    have h1 : x.1 ∈ (writerPost m outs).map (·.1) := by
      rw [← mapM_fst hqK₂]; exact List.mem_map_of_mem hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
    rw [← hpe]
    exact ⟨(writerPost_ids m outs p hp).1, (writerPost_ids m outs p hp).2.2⟩
  -- the section walk
  have hpI : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bI.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside))) :=
    fun base => runPayload_of_readsN (readsN_of_reads rI) 2 base
  let M₁ : Module :=
    { types := m.types.map Norm.recType, imports := m.imports,
      functions := m.functions, tables := m.tables, memories := m.memories, tags := m.tags,
      globals := m.globals, exports := m.exports, start := m.start, elem := m.elem }
  let dc₁ : Option Nat := if m.data.isEmpty then none else some m.data.length
  have hR₁ : Runs PK₁ (Inv {} [] [] none [] 0) (Inv M₁ (groupsOf es) [] dc₁ [] 11) :=
    Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (Runs.append (Runs.append (Runs.append (Runs.append
    (runs_types (M := {}) (G := []) (H := []) (dc := none) (B := []) m.types bT rfl nT
      fun base => runPayload_of_readsN (readsN_of_reads rT) 1 base)
    (runs_importsG m.imports es hsplit bI rfl nI hpI))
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
    (runs_dataCount m.data hf.data_len)
  have hce : bodies.isEmpty = m.code.isEmpty := by
    simp only [bodies, List.isEmpty_map]; rw [← houts, List.isEmpty_map]; cases m.code <;> rfl
  have hRK₁ := RunsK.post (RunsK.ofRuns hR₁ fun x hx => (h0K₁ x hx).1)
    (Q' := fun a => ∃ Hs, HSpec L [] Hs ∧ Inv M₁ (groupsOf es) Hs dc₁ [] 11 a)
    fun a ha => ⟨[], ⟨rfl, fun x hx => by cases hx⟩, ha⟩
  have hRK := RunsK.append (RunsK.append (RunsK.append (RunsK.append hRK₁
    (runs_hints L M₁ (groupsOf es) dc₁ [] (hintPayload L) hintSectionNames [] (fun n hn => hn)
      (by decide) (fun n hn hc => (hsecspec n hn hc).2)))
    (RunsK.post (RunsK.ofRuns (hce ▸ Runs.exists (R := HSpec L ([] ++ hintSectionNames))
      fun Hs _ => Runs.append (runs_code (M := M₁) (G := groupsOf es) (dc := dc₁) (H := Hs)
          bodies hbl hbs)
        (runs_data m.data bD rfl nD fun base => runPayload_of_readsN rD 11 base))
      fun x hx => (h0K₂ x hx).1)
      (Q' := fun a => ∃ Hs, HSpec L ([] ++ hintSectionNames) Hs ∧
        (InvCH { M₁ with data := m.data } (groupsOf es) dc₁ (bodies.map fun b => ⟨b.toArray⟩) {} []
          Hs a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false))
      fun a ⟨Hs, h1, ha⟩ => ⟨Hs, h1, ha.toCH⟩))
    (RunsK.exists (R := HSpec L ([] ++ hintSectionNames)) fun Hs _ =>
      runs_tfH (Hs := Hs) md.targetFeatures rnT rTF))
    (RunsK.exists (R := HSpec L ([] ++ hintSectionNames)) fun Hs _ =>
      runs_nameH (Hs := Hs) (TF := md.targetFeatures) hno rnN)
  obtain ⟨a, hloop, Hs, hHs, hinv⟩ := hRK rs hrsm 0 {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, (fun x hx => by cases hx), rfl, rfl⟩
  -- the layout
  have hlay : placementIssues (layOf rs) = [] := by
    obtain ⟨rA, rN, hrs1, eA, eN⟩ := List.map_eq_append_iff.mp hrsm
    obtain ⟨rB, rT, hrs2, eB, eT⟩ := List.map_eq_append_iff.mp eA
    obtain ⟨rC, rK₂, hrs3, eC, eK₂⟩ := List.map_eq_append_iff.mp eB
    obtain ⟨rK₁, rH, hrs4, eK₁, eH⟩ := List.map_eq_append_iff.mp eC
    obtain ⟨o₁, l₁⟩ := layOf_opt rnT eT
    obtain ⟨o₂, l₂⟩ := layOf_opt rnN eN
    have hl : layOf rs = layOf rK₁ ++ layOf rH ++ layOf rK₂ ++ (layOf rT ++ layOf rN) := by
      rw [hrs1, hrs2, hrs3, hrs4]; simp [layOf]
    rw [hl, l₁, l₂]
    refine placement_hints _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) List.filter_sublist
      (layOf_hints L (hintPayload L) (fun n hn hc => by
        obtain ⟨-, bn, o', hrn, -, he⟩ := hsecspec n hn hc
        exact ⟨bn, _, hrn, he⟩) hintSectionNames (fun n hn => hn) rH eH) _ _ _ _
    · simp only [layOf, List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := h0K₁ (idp s) (eK₁ ▸ List.mem_map_of_mem hs)
      have h1' : s.id ≠ 0 := h1
      exact ⟨h1, by simp [h1'], h2⟩
    · simp only [layOf, List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨h1, h2⟩ := h0K₂ (idp s) (eK₂ ▸ List.mem_map_of_mem hs)
      have h1' : s.id ≠ 0 := h1
      exact ⟨h1, by simp [h1'], h2⟩
  -- the code-metadata table
  have hLF : LF m.numFuncImports (cmdOf md) outs = L.filter fun x => decide (x.1 < 2 ^ 32) := by
    rw [← hL]; rfl
  have hout : ∀ k (hk : k < outs.length), outs[k] = g (m.code[k]'(hol ▸ hk), k) := by
    intro k hk; subst houts; simp
  have hgk : ∀ k (hk : k < outs.length), P (m.code[k]'(hol ▸ hk), k) outs[k] := by
    intro k hk
    rw [hout k hk]
    exact hg _ (List.mem_iff_getElem.mpr ⟨k, by simpa [hol] using hk, by simp⟩)
  have hfitsL : Fits.codeHints (LF m.numFuncImports (cmdOf md) outs) := by
    refine fits_LF _ _ _ (by simpa [hol] using hf.code_len) (fun k hk => ?_)
      (fun k _ => (hcmd k).2.2)
    obtain ⟨b', u, -, -, -, hs, hlt, -, -, hy⟩ := hgk k hk
    exact ⟨hs, hlt, hbody _ (List.getElem_mem hk), fun y hy' => (hy y hy').2⟩
  have hcs : ∀ n ∈ hintSectionNames,
      codeHintSection (LF m.numFuncImports (cmdOf md) outs) n = codeHintSection L n :=
    fun n hn => by rw [hLF]; exact codeHintSection_filter L hsec hn
  obtain ⟨t, ht, hto, htn, -, hagree, hprio, hkeys, hpkeys⟩ :=
    readHintSections_codeHints (LF m.numFuncImports (cmdOf md) outs) hfitsL Hs
      (fun n hn x hx => by
        have hxm := List.mem_of_find?_eq_some hx
        have hxn : x.1 = n := by simpa using List.find?_some hx
        obtain ⟨o', ho', he⟩ := hHs.2 x hxm
        rw [hcs n hn, ← hxn]
        exact ⟨o', ho', he⟩)
      (fun n hn hx => by
        rw [hcs n hn]
        have hnot : n ∉ Hs.map (·.1) := by
          intro hm
          obtain ⟨y, hy, hyn⟩ := List.mem_map.mp hm
          rw [List.find?_eq_none] at hx
          exact hx y hy (by simp [hyn])
        rw [hHs.1] at hnot
        simp only [List.nil_append, List.mem_filter, hn, true_and, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hnot
        cases hc : (codeHintSection L n).isEmpty
        · exact absurd hc hnot
        · exact List.isEmpty_iff.mp hc)
  -- the bodies
  have hbase : a.m.numFuncImports = m.numFuncImports := by rw [hinv.m]; rfl
  have hab : a.bodies.map (·.2) = outs.map fun o => (⟨o.bytes⟩ : ByteArray) := by
    rw [hinv.bodies]; simp [bodies]
  have habl : a.bodies.length = outs.length := by
    simpa using congrArg List.length hab
  have hatk : ∀ k (hk : k < outs.length), ∀ off,
      hintsAt off (tableHints t (m.numFuncImports + k)) = hintsAt off outs[k].hints.toList := by
    intro k hk off
    obtain ⟨b', u, -, -, -, -, -, -, -, hy⟩ := hgk k hk
    have := LW_filter_at m.numFuncImports (cmdOf md) outs (by rw [hL]; exact hsec) hk
      (fun y hy' => (hy y hy').1)
    rw [← this.1]
    exact hagree _ off
  have hptk : ∀ k, k < outs.length →
      tablePriority t (m.numFuncImports + k) = (cmdOf md k).priority := by
    intro k hk
    obtain ⟨b', u, -, -, -, -, -, -, -, hy⟩ := hgk k hk
    have := LW_filter_at m.numFuncImports (cmdOf md) outs (by rw [hL]; exact hsec) hk
      (fun y hy' => (hy y hy').1)
    rw [← this.2]
    exact hprio _
  let outs' := m.code.zipIdx.map fun x => (x.1, sortByIdx (cmdOf md x.2).hints)
  have hF : List.Forall₂ (BodyOKT t a.m.numFuncImports) a.bodies.zipIdx outs' := by
    refine forall2_of_getElem (by simp [outs', habl, hol]) fun i h₁ h₂ => ?_
    have hi : i < outs.length := by simpa [habl] using h₁
    obtain ⟨b', u, -, -, hloc, -, -, hex, hdet, -⟩ := hgk i hi
    have hbi : a.bodies[i].2 = ⟨outs[i].bytes⟩ := by
      have := congrArg (fun l => l[i]?) hab
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa [habl] using hi : i < a.bodies.length),
        List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
      exact this
    simp only [List.getElem_zipIdx, outs', List.getElem_map, BodyOKT, hbase, Nat.zero_add]
    rw [hbi]
    refine ⟨u, hloc, b', hex _ (fun off => ?_), hdet⟩
    simpa using hatk i hi off
  have hbodies := decodeBodies_ok_table a t outs' (fun f hfm => by
    rw [hbase, habl]
    have hfL : f ∈ (LF m.numFuncImports (cmdOf md) outs).map (·.1) := by
      rcases List.mem_append.mp hfm with h | h
      · exact hkeys f h
      · exact hpkeys f h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hfL
    obtain ⟨k, hk, rfl⟩ := mem_LW.mp (List.mem_filter.mp hx).1
    simp only
    omega) hF
  obtain ⟨d, hd, h1, h2, h3, h4, h5, h6⟩ := decode_of_loopH r.bytes.toList rs hrs a hloop _ _ _ _
    _ _ Hs hinv (by simp [M₁, bodies, hol, hf.functions_code]) rfl t ht hto htn _ _ hbodies hlay
  refine ⟨d, by simpa using hd, ?_, ?_, ?_, h4, h5, h6⟩
  · rw [h1]
    have : outs'.map (·.1) = m.code := by simp [outs', List.map_map, Function.comp_def]
    rw [this]
  · rw [h2, hbase, cmeta_eq md m.code m.numFuncImports t (fun k hk => hptk k (hol ▸ hk)) hmd
      (fun e he => by
        have := List.any_eq_false.mp hidx e he
        simpa using this)
      hne (fun e he x hx => (hhint e he x hx).1)]
    rfl
  · have hrun : (Binary.importEntries gs m.imports).run {} = .ok (es, {}) := by rw [himp]; rfl
    rw [h3]
    simp only [Norm.encoding, groupsOf, importEntries_groups hrun hpos hcov]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

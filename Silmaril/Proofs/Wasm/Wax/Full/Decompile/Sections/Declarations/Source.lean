module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations.Exports.Index
import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Sections Declarations
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lex FieldRoundTrip Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Validation
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

private theorem globalChars (i : Nat) :
    (Convert.globalName i).toList = 'g' :: '_' :: Nat.toDigits 10 i := by
  simp [Convert.globalName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]; rfl

public theorem globalIdent (i : Nat) (c : Char) (hc : idCont c = false) :
    IdentOk (Convert.globalName i) c = true := by
  have noPrefix : fixedTokens.all (fun p => !(p.1.toList.take 2 == ['g', '_'])) = true := by decide
  have free : (fixedTokens.map (·.1)).contains (Convert.globalName i) = false := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, List.mem_map]
    rintro ⟨p, hp, he⟩
    have h := List.all_eq_true.mp noPrefix p hp
    rw [he, globalChars] at h
    simp at h
  have longer : NoLonger ('g' :: '_' :: Nat.toDigits 10 i) c = true := by
    unfold NoLonger
    rw [List.all_eq_true]
    intro p hp
    have h := List.all_eq_true.mp noPrefix p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    right
    rw [Bool.eq_false_iff]
    intro hh
    obtain ⟨_, hx⟩ := List.isPrefixOf_iff_prefix.mp hh
    rw [← hx] at h
    simp at h
  simp only [IdentOk, globalChars, free, longer, hc]
  simp [List.all_eq_true, PlainStart]
  exact ⟨⟨⟨by decide, by decide⟩, by decide, (fun x hx => (MemPlainFuncSource.digit i x hx).1)⟩,
    (fun x hx => (MemPlainFuncSource.digit i x hx).2)⟩

variable (ms : List Wasm.MemoryType) (gs : List Cell)

private theorem globals (C : Context) :
    ∃ ts, globalsCheck? tyOkC constC C (gs.map Cell.global) = some ts ∧ ts.length = gs.length := by
  induction gs generalizing C with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    let gt := C.closeGlobalType g.global.type
    have h : globalCheck? tyOkC constC C g.global = some gt := by with_unfolding_all rfl
    obtain ⟨ts, ht, hlen⟩ := ih { C with globals := C.globals ++ [gt] }
    exact ⟨gt :: ts, by simp only [List.map_cons, globalsCheck?, h, ht], by simp [hlen]⟩

public theorem validates_iff : (validate? (core ms gs)).isSome ↔ ∀ mt ∈ ms, mt.Valid := by
  obtain ⟨ts, ok, _⟩ := globals gs (moduleCtx' (core ms gs) [] [] [])
  unfold core at ok
  simp [validate?, checkModule?, core, defaultCheckers, ok, allPairs, memCheck, memTypeCheck,
    typesCheck?]

private theorem checkedExports (slots : List Slot) (C : Context)
    (hlen : C.globals.length = slots.length) :
    ∃ ts, (exportList slots).mapM (exportCheck? C) = some ts := by
  suffices ∀ es : List Wasm.Export, (∀ e ∈ es, ∃ t, exportCheck? C e = some t) →
      ∃ ts, es.mapM (exportCheck? C) = some ts by
    apply this
    intro e he
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp he
    have hi := List.snd_lt_of_mem_zipIdx hx
    have h : (Convert.idx x.2).val < C.globals.length := by
      rw [hlen]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    change ∃ t, C.globals[(Convert.idx x.2).val]?.map CExternType.global = some t
    rw [List.getElem?_eq_getElem h]
    exact ⟨_, rfl⟩
  intro es
  induction es with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons e es ih =>
    intro h
    obtain ⟨t, ht⟩ := h e (by simp)
    obtain ⟨ts, hs⟩ := ih (fun e he => h e (by simp [he]))
    exact ⟨t :: ts, by simp [List.mapM_cons, ht, hs]⟩

public theorem exportValidates_iff (slots : List Slot) :
    (validate? (exportCore ms slots)).isSome ↔
      (∀ mt ∈ ms, mt.Valid) ∧ (names slots).Nodup := by
  let m := exportCore ms slots
  let C' := moduleCtx' m [] [] []
  obtain ⟨ts, ok, hlen⟩ := globals (slots.map Slot.cell) C'
  obtain ⟨es, he⟩ := checkedExports slots (moduleCtx m C' [] [] ts [] [])
    (by change ts.length = slots.length; simpa using hlen)
  simp only [C', m, exportCore, core, List.map_map] at ok he
  simp [validate?, checkModule?, exportCore, core, defaultCheckers, ok, allPairs, memCheck,
    memTypeCheck, typesCheck?, he, exportNames]
  split_ifs <;> simp_all

private theorem initEq (b : BitVec 32) :
    Convert.unascribe (Convert.intLit .i32 b) = intLitAt b Loc.dummy Loc.dummy Loc.dummy := by
  change Convert.unascribe (intLitAt b _ _ _) = _
  unfold intLitAt; split <;> rfl

private theorem globalEq (g : Cell) (i : Nat) :
    Convert.globalField (core ms gs) i g.global = .ok (Site.field { key := (g, i) }) := by
  obtain ⟨m, b⟩ := g
  cases m <;> simp only [Site.field, ← initEq] <;> with_unfolding_all rfl

public theorem fields (hv : ∀ mt ∈ ms, mt.Valid) : Fields (core ms gs) (ast ms gs) := by
  have valid := validate?_isSome_iff.mp ((validates_iff ms gs).mpr hv)
  obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid valid
  have he : ExportOrder.ExportsInFieldOrder (core ms gs) := by
    simp [ExportOrder.ExportsInFieldOrder, Convert.loweredExports, core]
  refine ⟨⟨valid, he, by simp [core], rfl, rfl, rfl, rfl⟩, bs, hb, hflat,
    [], [], gs.zipIdx.map (fun x => Site.field { key := x }), [], .nil, .nil, ?_, ?_, ?_⟩
  · have aux (xs : List Cell) (k : Nat) :
        List.Forall₂ (fun x f => Convert.globalField (core ms gs) x.2 x.1 = .ok f)
          ((xs.map Cell.global).zipIdx k) ((xs.zipIdx k).map (fun x => Site.field { key := x })) := by
      induction xs generalizing k with
      | nil => exact .nil
      | cons g xs ih => exact .cons (globalEq ms gs g k) (ih (k+1))
    simpa [ExportOrder.ngi, core] using aux gs 0
  · simp [core]
  · simp [ast, MemPrefix.fields, core]; intros; rfl

public theorem readable : Readable (ast ms gs) := by
  intro f h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨mt, i⟩, _, rfl⟩ := List.mem_map.mp h
    have hi := MemPlainFuncSource.memIdent i ':' (by decide)
    have hrt := MemPlain.fieldRT_mem _ (MemPlain.waxAddr mt.address)
      (UInt64.ofNat mt.limits.min.val) (mt.limits.max.map fun x => UInt64.ofNat x.val) hi
    refine ⟨_, _, ?_, hrt⟩
    cases mt with
    | mk a lim => cases a <;> rfl
  · obtain ⟨⟨g, i⟩, _, rfl⟩ := List.mem_map.mp h
    refine ⟨_, _, ?_, GlobalRoundTrip.fieldRT_i32Global g.isMut _ g.bits (globalIdent i ':' (by decide))⟩
    have lit : intLitAt g.bits Loc.dummy Loc.dummy Loc.dummy = litWax .i32 g.bits := by
      erw [← intLit_eq_litWax .i32 g.bits]; rfl
    simp only [Site.field, lit]
    rfl

variable (slots : List Slot)

private theorem exportGlobalEq (hcap : slots.length ≤ 2^32)
    (x : Slot × Nat) (hx : x ∈ slots.zipIdx) :
    Convert.globalField (exportCore ms slots) x.2 x.1.cell.global =
      .ok (ExportSite.field { key := x }) := by
  have attr : Convert.exportAttrs (exportCore ms slots) (.global ⟨Convert.idx x.2⟩) =
      x.1.names.map (fun n => exportNameAt n .dummy .dummy) := by
    unfold Convert.exportAttrs
    rw [show (exportCore ms slots).exports = exportList slots from rfl,
      exportLookup slots 0 (by simpa using hcap) x hx, atIndex, List.map_map]
    rfl
  simp only [Convert.globalField, attr, ExportSite.field, ← initEq]
  rcases x with ⟨⟨⟨m, b⟩, n⟩, i⟩
  cases m <;> with_unfolding_all rfl

public theorem exportFields (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) : Fields (exportCore ms slots) (exportAst ms slots) := by
  have valid := validate?_isSome_iff.mp ((exportValidates_iff ms slots).mpr ⟨hv, hn⟩)
  obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid valid
  have he : ExportOrder.ExportsInFieldOrder (exportCore ms slots) :=
    congrArg (List.map ExportOrder.exportKey) (ordered ms slots hcap)
  refine ⟨⟨valid, he, by simp [exportCore, core], rfl, rfl, rfl, rfl⟩, bs, hb, hflat,
    [], [], slots.zipIdx.map (fun x => ExportSite.field { key := x }), [], .nil, .nil, ?_, ?_, ?_⟩
  · rw [show (exportCore ms slots).globals = (slots.map Slot.cell).map Cell.global from rfl,
      ← List.map_zipIdx, ← List.map_zipIdx, List.forall₂_map_left_iff, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_same]
    intro x hx
    rw [show ExportOrder.ngi (exportCore ms slots) = 0 from rfl, Nat.zero_add]
    exact exportGlobalEq ms slots hcap x hx
  · simp [exportCore, core]
  · simp [exportAst, MemPrefix.fields, exportCore, core, Convert.memField, Convert.exportAttrs,
      memoryFilter]

public theorem exportReadable : Readable (exportAst ms slots) := by
  intro f h
  rcases List.mem_append.mp h with h | h
  · exact readable ms [] f (List.mem_append_left _ h)
  · obtain ⟨⟨⟨g, n⟩, i⟩, _, rfl⟩ := List.mem_map.mp h
    have hi := globalIdent i ':' (by decide)
    have lit : intLitAt g.bits Loc.dummy Loc.dummy Loc.dummy = litWax .i32 g.bits := by
      erw [← intLit_eq_litWax .i32 g.bits]; rfl
    simp only [ExportSite.field, lit]
    cases n with
    | none => exact ⟨_, _, rfl, GlobalRoundTrip.fieldRT_i32Global g.isMut _ g.bits hi⟩
    | some name =>
      exact ⟨_, _, rfl, ExportGlobalRoundTrip.fieldRT_exportI32Global name g.isMut _ g.bits hi⟩

public theorem exportSource (hv : ∀ mt ∈ ms, mt.Valid) (hn : (names slots).Nodup)
    (hcap : slots.length ≤ 2^32) :
    let m := exportCore ms slots
    let d := exportAst ms slots
    Convert.decompile m = .ok d ∧ ∃ s p, Render.render d = .ok s ∧
      parseString s = .ok p ∧ parseBytes s.toUTF8 = .ok p ∧
      relocModule Loc.dummy p = d ∧ RoundTrip.sourcePrefix m = .ok p := by
  have hf := exportFields ms slots hv hn hcap
  obtain ⟨s, p, hr, hp, he, hs⟩ := Sections.source hf (exportReadable ms slots)
  exact ⟨Sections.decompile_iff.mpr hf, s, p, hr, hp, hp, he, hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.Declarations

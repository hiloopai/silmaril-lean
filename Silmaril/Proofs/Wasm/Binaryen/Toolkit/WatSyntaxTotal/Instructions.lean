module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Types
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Float
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxSound

@[expose] public section

/-! # Totality of canonical WAT syntax: instructions -/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-! ## Keywords of instructions without immediates -/

/-- Strings of identifier characters. -/
def IdStr (s : String) : Prop := ∀ c ∈ s.toList, IsIdChar c

instance (s : String) : Decidable (IdStr s) := inferInstanceAs (Decidable (∀ c ∈ s.toList, _))

theorem idStr_append {a b : String} (ha : IdStr a) (hb : IdStr b) : IdStr (a ++ b) := by
  intro c hc
  rw [String.toList_append] at hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem kwOK_append {a b : String} (ha : KwOK a) (hb : IdStr b) : KwOK (a ++ b) := by
  obtain ⟨hne, hid, h1, h2⟩ := ha
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
  have hh : (a ++ b).toList.head? = some c := by rw [String.toList_append, hc]; rfl
  refine ⟨by rw [String.toList_append, hc]; simp, idStr_append hid hb, ?_, ?_⟩
  · rw [hh]; rw [hc] at h1; simpa using h1
  · rw [hh]; rw [hc] at h2; simpa using h2

theorem idStr_sx (s : Signedness) : IdStr (Text.Core.sxName s) := by cases s <;> decide

theorem kwOK_it (t : IntType) : KwOK (Text.Core.itName t ++ ".") := by cases t <;> decide

theorem kwOK_ft (t : FloatType) : KwOK (Text.Core.ftName t ++ ".") := by cases t <;> decide

theorem idStr_intBin (op : IntBinOp) : IdStr (Text.Core.intBinName op) := by
  cases op <;> first | decide | exact idStr_append (by decide) (idStr_sx _)

theorem idStr_intRel (op : IntRelOp) : IdStr (Text.Core.intRelName op) := by
  cases op <;> first | decide | exact idStr_append (by decide) (idStr_sx _)

theorem idStr_floatUn (op : FloatUnOp) : IdStr (Text.Core.floatUnName op) := by cases op <;> decide

theorem idStr_floatBin (op : FloatBinOp) : IdStr (Text.Core.floatBinName op) := by
  cases op <;> decide

theorem idStr_floatRel (op : FloatRelOp) : IdStr (Text.Core.floatRelName op) := by
  cases op <;> decide

theorem idStr_numeral (n : Nat) : IdStr (toString n) := (numeral_kwOK n).2.1

theorem kwOK_convert (op : ConvertOp) : KwOK (Text.Core.convertName op) := by
  have it : ∀ t, KwOK (Text.Core.itName t) := fun t => by cases t <;> decide
  have ft : ∀ t, KwOK (Text.Core.ftName t) := fun t => by cases t <;> decide
  cases op with
  | trunc src dst s =>
    exact kwOK_append (kwOK_append (kwOK_append (kwOK_append (it dst) (by decide)) (by cases src <;> decide))
      (by decide)) (idStr_sx s)
  | truncSat src dst s =>
    exact kwOK_append (kwOK_append (kwOK_append (kwOK_append (it dst) (by decide)) (by cases src <;> decide))
      (by decide)) (idStr_sx s)
  | convert src dst s =>
    exact kwOK_append (kwOK_append (kwOK_append (kwOK_append (ft dst) (by decide)) (by cases src <;> decide))
      (by decide)) (idStr_sx s)
  | extend s => exact kwOK_append (by decide) (idStr_sx s)
  | reinterpretInt t => cases t <;> decide
  | reinterpretFloat t => cases t <;> decide
  | _ => decide

theorem nullary_out {i : Instr} (h : Nullary i) :
    ∃ s, instructionSyntax? i = some [K s] ∧ KwOK s := by
  cases h with
  | intUnOp t op h =>
    cases op with
    | extend size =>
      simp only [Text.Core.intUnName] at h
      by_cases hw : size.width < t.width
      · refine ⟨Text.Core.itName t ++ "." ++ ("extend" ++ toString size.width ++ "_s"), ?_,
          kwOK_append (kwOK_it t) (idStr_append (idStr_append (a := "extend") (by decide)
          (idStr_numeral size.width)) (b := "_s") (by decide))⟩
        simp [instructionSyntax?, Text.Core.nullaryName, Text.Core.intUnName, hw]
      · simp [hw] at h
    | _ => exact ⟨_, rfl, kwOK_append (kwOK_it t) (by decide)⟩
  | i31Get s => exact ⟨_, rfl, kwOK_append (by decide) (idStr_sx s)⟩
  | intBinOp t op => exact ⟨_, rfl, kwOK_append (kwOK_it t) (idStr_intBin op)⟩
  | intTestOp t => exact ⟨_, rfl, by cases t <;> decide⟩
  | intRelOp t op => exact ⟨_, rfl, kwOK_append (kwOK_it t) (idStr_intRel op)⟩
  | floatUnOp t op => exact ⟨_, rfl, kwOK_append (kwOK_ft t) (idStr_floatUn op)⟩
  | floatBinOp t op => exact ⟨_, rfl, kwOK_append (kwOK_ft t) (idStr_floatBin op)⟩
  | floatRelOp t op => exact ⟨_, rfl, kwOK_append (kwOK_ft t) (idStr_floatRel op)⟩
  | convert op => exact ⟨_, rfl, kwOK_convert op⟩
  | _ => exact ⟨_, rfl, by decide⟩

/-! ## Leaf instructions -/

theorem kw_list_out {s : String} (hs : KwOK s) {xs : List Text.SExp}
    (hxs : ∀ x ∈ xs, WatPrintable x) : ∀ x ∈ K s :: xs, WatPrintable x :=
  printable_cons (kw_printable hs) hxs

/-- A successful keyword-headed list of printable results. -/
def OutK (o : Option (List Text.SExp)) : Prop :=
  ∃ s xs, o = some (K s :: xs) ∧ KwOK s ∧ ∀ x ∈ xs, WatPrintable x

theorem OutK.outL {o : Option (List Text.SExp)} (h : OutK o) : OutL o := by
  obtain ⟨s, xs, ho, hs, pxs⟩ := h
  exact ⟨_, ho, kw_list_out hs pxs⟩

theorem OutK.list {o : Option (List Text.SExp)} (h : OutK o) :
    ∃ xs, o = some xs ∧ WatPrintable (L xs) := by
  obtain ⟨s, xs, ho, hs, pxs⟩ := h
  exact ⟨_, ho, list_printable hs pxs⟩

theorem idx1 {k : IndexKind} (x : Wasm.Idx k) {s : String} (hs : KwOK s)
    {o : Option (List Text.SExp)} (ho : o = (indexSyntax? x).bind fun y => some [K s, y]) :
    OutK o := by
  obtain ⟨y, hy, py⟩ := indexSyntax?_out x
  exact ⟨s, [y], by rw [ho, hy]; rfl, hs, printable_cons py (by simp)⟩

theorem idx2 {k k' : IndexKind} (x : Wasm.Idx k) (x' : Wasm.Idx k') {s : String} (hs : KwOK s)
    {o : Option (List Text.SExp)}
    (ho : o = (indexSyntax? x).bind fun y => (indexSyntax? x').bind fun y' => some [K s, y, y']) :
    OutK o := by
  obtain ⟨y, hy, py⟩ := indexSyntax?_out x
  obtain ⟨y', hy', py'⟩ := indexSyntax?_out x'
  exact ⟨s, [y, y'], by rw [ho, hy, hy']; rfl, hs, printable_cons py (printable_cons py' (by simp))⟩

theorem castOut {s : String} (hs : KwOK s) (l : LabelIdx) (r r' : RefType)
    {o : Option (List Text.SExp)}
    (ho : o = (indexSyntax? l).bind fun y => (refSyntax? r).bind fun z =>
      (refSyntax? r').bind fun z' => some [K s, y, z, z']) : OutK o := by
  obtain ⟨y, hy, py⟩ := indexSyntax?_out l
  obtain ⟨z, hz, pz⟩ := refSyntax?_out r
  obtain ⟨z', hz', pz'⟩ := refSyntax?_out r'
  exact ⟨s, [y, z, z'], by rw [ho, hy, hz, hz']; rfl, hs,
    printable_cons py (printable_cons pz (printable_cons pz' (by simp)))⟩

theorem oneOut {s : String} (hs : KwOK s) {p : Option Text.SExp} (hp : Out p)
    {o : Option (List Text.SExp)} (ho : o = p.bind fun y => some [K s, y]) : OutK o := by
  obtain ⟨y, hy, py⟩ := hp
  exact ⟨s, [y], by rw [ho, hy]; rfl, hs, printable_cons py (by simp)⟩

theorem leafK_out {i : Instr} (h : Leaf i) : OutK (instructionSyntax? i) := by
  cases h with
  | nullary h =>
    obtain ⟨s, hs, ks⟩ := nullary_out h
    exact ⟨s, [], hs, ks, by simp⟩
  | intConst t b =>
    cases t
    · exact oneOut (s := "i32.const") (by decide) (bitsSyntax?_out b) rfl
    · exact oneOut (s := "i64.const") (by decide) (bitsSyntax?_out b) rfl
  | floatConst t b =>
    cases t
    · exact oneOut (s := "f32.const") (by decide) (floatBitsSyntax?_out .f32 b) rfl
    · exact oneOut (s := "f64.const") (by decide) (floatBitsSyntax?_out .f64 b) rfl
  | localGet x => exact idx1 x (s := "local.get") (by decide) rfl
  | localSet x => exact idx1 x (s := "local.set") (by decide) rfl
  | localTee x => exact idx1 x (s := "local.tee") (by decide) rfl
  | globalGet x => exact idx1 x (s := "global.get") (by decide) rfl
  | globalSet x => exact idx1 x (s := "global.set") (by decide) rfl
  | call x => exact idx1 x (s := "call") (by decide) rfl
  | br x => exact idx1 x (s := "br") (by decide) rfl
  | brIf x => exact idx1 x (s := "br_if") (by decide) rfl
  | brOnNull x => exact idx1 x (s := "br_on_null") (by decide) rfl
  | brOnNonNull x => exact idx1 x (s := "br_on_non_null") (by decide) rfl
  | callRef x => exact idx1 x (s := "call_ref") (by decide) rfl
  | returnCall x => exact idx1 x (s := "return_call") (by decide) rfl
  | returnCallRef x => exact idx1 x (s := "return_call_ref") (by decide) rfl
  | throw x => exact idx1 x (s := "throw") (by decide) rfl
  | refFunc x => exact idx1 x (s := "ref.func") (by decide) rfl
  | structNew x => exact idx1 x (s := "struct.new") (by decide) rfl
  | structNewDefault x => exact idx1 x (s := "struct.new_default") (by decide) rfl
  | arrayNew x => exact idx1 x (s := "array.new") (by decide) rfl
  | arrayNewDefault x => exact idx1 x (s := "array.new_default") (by decide) rfl
  | arraySet x => exact idx1 x (s := "array.set") (by decide) rfl
  | arrayFill x => exact idx1 x (s := "array.fill") (by decide) rfl
  | arrayGet sg x =>
    rcases sg with _ | _ | _
    · exact idx1 x (s := "array.get") (by decide) rfl
    · exact idx1 x (s := "array.get_s") (by decide) rfl
    · exact idx1 x (s := "array.get_u") (by decide) rfl
  | structGet sg x f =>
    rcases sg with _ | _ | _
    · exact idx2 x f (s := "struct.get") (by decide) rfl
    · exact idx2 x f (s := "struct.get_s") (by decide) rfl
    · exact idx2 x f (s := "struct.get_u") (by decide) rfl
  | structSet x f => exact idx2 x f (s := "struct.set") (by decide) rfl
  | arrayCopy x y => exact idx2 x y (s := "array.copy") (by decide) rfl
  | arrayNewFixed x n =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    obtain ⟨z, hz, pz⟩ := unsignedSyntax?_out (width := 32) n.isLt
    exact ⟨"array.new_fixed", [y, z], by simp only [instructionSyntax?, hy, hz]; rfl, by decide,
      printable_cons py (printable_cons pz (by simp))⟩
  | refNull ht => exact oneOut (s := "ref.null") (by decide) (heapSyntax?_out ht) rfl
  | refTest r => exact oneOut (s := "ref.test") (by decide) (refSyntax?_out r) rfl
  | refCast r => exact oneOut (s := "ref.cast") (by decide) (refSyntax?_out r) rfl
  | brOnCast l r r' => exact castOut (s := "br_on_cast") (by decide) l r r' rfl
  | brOnCastFail l r r' => exact castOut (s := "br_on_cast_fail") (by decide) l r r' rfl
  | selectNone => exact ⟨"select", [], rfl, by decide, by simp⟩
  | selectSome ts h =>
    obtain ⟨xs, hxs, pxs⟩ := valuesSyntax?_out ts
    have hc : ¬ ts.length ≥ 2 ^ 32 := by simp only [U32Len] at h; omega
    exact ⟨"select", [L (K "result" :: xs)], by simp only [instructionSyntax?, hc, hxs]; rfl,
      by decide, printable_cons (list_printable (by decide) pxs) (by simp)⟩
  | brTable ls l h =>
    obtain ⟨xs, hxs, pxs⟩ := mapM_out (xs := ls ++ [l]) (f := indexSyntax?) (P := WatPrintable)
      fun x _ => indexSyntax?_out x
    have hc : ¬ (ls ++ [l]).length ≥ 2 ^ 32 := by simp only [U32Len] at h; omega
    exact ⟨"br_table", xs, by simp only [instructionSyntax?, hc, hxs]; rfl, by decide, pxs⟩

theorem leaf_out {i : Instr} (h : Leaf i) : OutL (instructionSyntax? i) := (leafK_out h).outL

/-! ## Structured instructions -/


theorem ctxFor_labels {m : Wasm.Module} {I : Text.Core.IdCtx} (h : CtxFor m I)
    (l : List (Option String)) : CtxFor m { I with labels := l } := h

theorem treeAt_leaf {i : Instr} (h : Leaf i) (f : Nat) (I : Text.Core.IdCtx) :
    instructionTreeAtFuel? (f + 1) I i = instructionSyntax? i := by
  cases h with
  | nullary h => cases h <;> rfl
  | _ => rfl

theorem depth_leaf {i : Instr} (h : Leaf i) : instructionDepth i = 1 := by
  cases h with
  | nullary h => cases h <;> rfl
  | _ => rfl

theorem depth_mem {j : Instr} : ∀ {is : List Instr}, j ∈ is → instructionDepth j ≤ instructionDepths is
  | i :: is, h => by
    rw [instructionDepths]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depth_mem h) (Nat.le_max_right _ _)

theorem printable_flatten {ps : List (List Text.SExp)} (h : ∀ p ∈ ps, ∀ x ∈ p, WatPrintable x) :
    ∀ x ∈ ps.flatten, WatPrintable x := by
  intro x hx
  obtain ⟨p, hp, hxp⟩ := List.mem_flatten.mp hx
  exact h p hp x hxp

theorem blockAt_out {m : Wasm.Module} {I : Text.Core.IdCtx} (hI : CtxFor m I) {bt : BlockType}
    (h : BlockOK m bt) : OutL (blockTypeSyntaxAt? I bt) := by
  cases h with
  | empty => exact ⟨_, rfl, printable_cons (list_printable (s := "result") (by decide) (by simp)) (by simp)⟩
  | value t =>
    obtain ⟨v, hv, pv⟩ := valueSyntax?_out t
    exact ⟨[L [K "result", v]], by simp only [blockTypeSyntaxAt?, blockTypeSyntax?, hv]; rfl,
      printable_cons (list_printable (by decide) (printable_cons pv (by simp))) (by simp)⟩
  | typeIdx hx =>
    rename_i x
    obtain ⟨ft, hft⟩ := hI x hx
    obtain ⟨y, hy, py⟩ := indexSyntax?_out x
    exact ⟨[L [K "type", y]], by simp only [blockTypeSyntaxAt?, hft, hy]; rfl,
      printable_cons (list_printable (by decide) (printable_cons py (by simp))) (by simp)⟩

theorem catch_out (c : Catch) : Out (catchSyntax? c) := by
  cases c with
  | catch_ t l =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out t
    obtain ⟨z, hz, pz⟩ := indexSyntax?_out l
    exact ⟨L [K "catch", y, z], by simp only [catchSyntax?, hy, hz]; rfl,
      list_printable (by decide) (printable_cons py (printable_cons pz (by simp)))⟩
  | catchRef t l =>
    obtain ⟨y, hy, py⟩ := indexSyntax?_out t
    obtain ⟨z, hz, pz⟩ := indexSyntax?_out l
    exact ⟨L [K "catch_ref", y, z], by simp only [catchSyntax?, hy, hz]; rfl,
      list_printable (by decide) (printable_cons py (printable_cons pz (by simp)))⟩
  | catchAll l =>
    obtain ⟨z, hz, pz⟩ := indexSyntax?_out l
    exact ⟨L [K "catch_all", z], by simp only [catchSyntax?, hz]; rfl,
      list_printable (by decide) (printable_cons pz (by simp))⟩
  | catchAllRef l =>
    obtain ⟨z, hz, pz⟩ := indexSyntax?_out l
    exact ⟨L [K "catch_all_ref", z], by simp only [catchSyntax?, hz]; rfl,
      list_printable (by decide) (printable_cons pz (by simp))⟩

theorem body_out {m : Wasm.Module} {f : Nat} {body : List Instr}
    (ih : ∀ j ∈ body, ∀ fuel, instructionDepth j ≤ fuel → ∀ I, CtxFor m I →
      OutL (instructionTreeAtFuel? fuel I j))
    (hd : instructionDepths body ≤ f) {I : Text.Core.IdCtx} (hI : CtxFor m I) :
    ∃ ps, body.mapM (instructionTreeAtFuel? f I) = some ps ∧ ∀ x ∈ ps.flatten, WatPrintable x := by
  obtain ⟨ps, hps, pps⟩ := mapM_out (xs := body) (f := instructionTreeAtFuel? f I)
    (P := fun p => ∀ x ∈ p, WatPrintable x)
    fun j hj => ih j hj f (Nat.le_trans (depth_mem hj) hd) I hI
  exact ⟨ps, hps, printable_flatten pps⟩

theorem treeAt_out {m : Wasm.Module} {i : Instr} (h : InstrOK m i) :
    ∀ fuel, instructionDepth i ≤ fuel → ∀ I, CtxFor m I → OutL (instructionTreeAtFuel? fuel I i) := by
  induction h with
  | leaf h =>
    intro fuel hf I _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by rw [depth_leaf h] at hf; omega⟩
    rw [treeAt_leaf h]
    exact leaf_out h
  | callIndirect x hy =>
    rename_i y
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    obtain ⟨ft, hft⟩ := hI y hy
    obtain ⟨a, ha, pa⟩ := indexSyntax?_out x
    obtain ⟨b, hb, pb⟩ := indexSyntax?_out y
    exact ⟨[K "call_indirect", a, L [K "type", b]],
      by simp only [instructionTreeAtFuel?, instructionSyntaxAt?, hft, ha, hb]; rfl,
      kw_list_out (by decide) (printable_cons pa (printable_cons
        (list_printable (by decide) (printable_cons pb (by simp))) (by simp)))⟩
  | returnCallIndirect x hy =>
    rename_i y
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    obtain ⟨ft, hft⟩ := hI y hy
    obtain ⟨a, ha, pa⟩ := indexSyntax?_out x
    obtain ⟨b, hb, pb⟩ := indexSyntax?_out y
    exact ⟨[K "return_call_indirect", a, L [K "type", b]],
      by simp only [instructionTreeAtFuel?, instructionSyntaxAt?, hft, ha, hb]; rfl,
      kw_list_out (by decide) (printable_cons pa (printable_cons
        (list_printable (by decide) (printable_cons pb (by simp))) (by simp)))⟩
  | @block bt body hb _ ih =>
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    have hd : instructionDepths body ≤ f := by simp [instructionDepth] at hf; omega
    obtain ⟨hs, hhs, phs⟩ := blockAt_out hI hb
    obtain ⟨ps, hps, pps⟩ := body_out ih hd (ctxFor_labels hI (none :: I.labels))
    exact ⟨_, by simp only [instructionTreeAtFuel?, hhs, hps]; rfl,
      printable_cons (list_printable (by decide) (printable_append phs pps)) (by simp)⟩
  | @loop bt body hb _ ih =>
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    have hd : instructionDepths body ≤ f := by simp [instructionDepth] at hf; omega
    obtain ⟨hs, hhs, phs⟩ := blockAt_out hI hb
    obtain ⟨ps, hps, pps⟩ := body_out ih hd (ctxFor_labels hI (none :: I.labels))
    exact ⟨_, by simp only [instructionTreeAtFuel?, hhs, hps]; rfl,
      printable_cons (list_printable (by decide) (printable_append phs pps)) (by simp)⟩
  | @if_ bt l r hb _ _ ihl ihr =>
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    have hdl : instructionDepths l ≤ f := by simp [instructionDepth] at hf; omega
    have hdr : instructionDepths r ≤ f := by simp [instructionDepth] at hf; omega
    obtain ⟨hs, hhs, phs⟩ := blockAt_out hI hb
    obtain ⟨ls, hls, pls⟩ := body_out ihl hdl (ctxFor_labels hI (none :: I.labels))
    obtain ⟨rs, hrs, prs⟩ := body_out ihr hdr (ctxFor_labels hI (none :: I.labels))
    exact ⟨_, by simp only [instructionTreeAtFuel?, hhs, hls, hrs]; rfl,
      printable_cons (list_printable (by decide) (printable_append phs
        (printable_cons (list_printable (by decide) pls)
          (printable_cons (list_printable (by decide) prs) (by simp))))) (by simp)⟩
  | @tryTable bt cs body hb _ ih =>
    intro fuel hf I hI
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [instructionDepth] at hf; omega⟩
    have hd : instructionDepths body ≤ f := by simp [instructionDepth] at hf; omega
    obtain ⟨hs, hhs, phs⟩ := blockAt_out hI hb
    obtain ⟨xs, hxs, pxs⟩ := mapM_out (xs := cs) (f := catchSyntax?) (P := WatPrintable)
      fun c _ => catch_out c
    obtain ⟨ps, hps, pps⟩ := body_out ih hd (ctxFor_labels hI (none :: I.labels))
    exact ⟨_, by simp only [instructionTreeAtFuel?, hhs, hxs, hps]; rfl,
      printable_cons (list_printable (by decide) (printable_append (printable_append phs pxs) pps))
        (by simp)⟩

theorem treeAt?_out {m : Wasm.Module} {i : Instr} (h : InstrOK m i) {I : Text.Core.IdCtx}
    (hI : CtxFor m I) : OutL (instructionTreeAt? I i) :=
  treeAt_out h _ (Nat.le_refl _) I hI

theorem tree?_out {i : Instr} (h : Leaf i) : OutL (instructionTree? i) := by
  obtain ⟨xs, hxs, pxs⟩ := leaf_out h
  exact ⟨xs, instructionTree?_of_leaf hxs, pxs⟩

theorem constantSyntax?_out {e : Expr} (h : ConstOK e) : OutL (constantSyntax? e) := by
  obtain ⟨ps, hps, pps⟩ := mapM_out (xs := e) (f := instructionTree?)
    (P := fun p => ∀ x ∈ p, WatPrintable x) fun i hi => tree?_out (h i hi)
  exact ⟨ps.flatten, by simp only [constantSyntax?, hps]; rfl, printable_flatten pps⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

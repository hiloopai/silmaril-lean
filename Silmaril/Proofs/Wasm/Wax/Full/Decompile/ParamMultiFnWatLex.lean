module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the full lexer on Wax's multi-function `.plain` text with declared locals

This joins the multi-function lexer (`KTreesWatLex`) with the declared-local chunks
(`DWatLex`). The type lines and each function's two head lines are lexed with the `KTree`
pieces, which depend only on the function's width. Each function's local items are laid out by
the printer's `fill` into some non-empty chunking (`DWatLayout.fill_chunks`), lexed by
`chunkPieces`. Body lines are lexed for the words `mWords`.

* `LexOK ls ts`: the lines `ls` are spelled by a well-formed piece list whose tokens are those of
  the trees `ts`. It is closed under concatenation (`LexOK.append`).
* `fn_lexOK`: function `i`'s lines lex to its field tree `mFnTree i f name`.
* `lex_multi`, `bracket_multi` and `sexpWatFullExec_multiWatText`: the full reader on
  `multiWatText fs` gives `multiDoc fs`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex
  (chunks_of_map chunkPieces dItem chunk_chars chunkPieces_wf localWord_ok chunks_toks)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append
  brackets brackets_elems)

/-! ## Lines that lex to trees -/

/-- The lines `ls` are spelled by a well-formed piece list with the tokens of the trees `ts`. -/
def LexOK (ls : List Wat.Line) (ts : List SExp) : Prop :=
  ∃ P : List FPiece, (ls.flatMap fun l => (l.render ++ "\n").toList) = fcharsOf P ∧
    FWF P = true ∧ ftoksOf P = elemToks ts

theorem LexOK.append {l₁ l₂ : List Wat.Line} {t₁ t₂ : List SExp} (h₁ : LexOK l₁ t₁)
    (h₂ : LexOK l₂ t₂) : LexOK (l₁ ++ l₂) (t₁ ++ t₂) := by
  obtain ⟨P₁, c₁, w₁, k₁⟩ := h₁
  obtain ⟨P₂, c₂, w₂, k₂⟩ := h₂
  by_cases hP : P₁ = []
  · subst hP
    refine ⟨P₂, ?_, w₂, ?_⟩
    · rw [List.flatMap_append, c₁, c₂]; rfl
    · rw [elemToks_append, ← k₁, k₂]; rfl
  · refine ⟨P₁ ++ P₂, ?_, FWF_append _ _ w₁ w₂ hP, ?_⟩
    · rw [List.flatMap_append, c₁, c₂, fcharsOf_append]
    · rw [elemToks_append, ftoksOf_append, k₁, k₂]

theorem lexOK_nil : LexOK [] [] := ⟨[], rfl, rfl, rfl⟩

theorem lexOK_type (t : Silmaril.Wasm.IntType) : LexOK (kTypeLines t) [kTypeTree t] :=
  ⟨typePieces t, type_chars t, typePieces_wf t, by rw [type_toks]; simp [elemToks]⟩

/-! ## One function -/

/-- A `KFn` of width `t`; only its width is read by the head pieces. -/
abbrev kf (t : Silmaril.Wasm.IntType) : KFn := ⟨t, .param 0⟩

theorem mhead_eq (i : Nat) (f : MFn) (name : String) :
    Wat.funcHeadLines 0 ("func" :: Wat.optId (some (Convert.funcName i)) ++ Wat.exportToks [name] ++
        ((kTypeUse f.t).1.map fun x => [Wat.paren ["type", Wat.idx x]]).getD [])
      (Wat.sigItems (kTypeUse f.t)) =
    [⟨0, firstText i (kf f.t) name⟩, ⟨1, sigText f.t⟩] := by
  have h := head_eq i (kf f.t) name
  rw [show Wat.fillLines 1 [] = [] from rfl, List.append_nil] at h
  exact h

theorem mLocalItems_eq (f : MFn) :
    mLocalItems f = ((List.range f.nl).map (2 + ·)).map (dItem f.t) := by
  simp [mLocalItems, locLocals, dItem, Function.comp_def]

/-- Every local item `(local $x_k T)` is non-empty and fits at column `2`. -/
theorem localItems_fit (f : MFn) (hl : 2 + f.nl < 2 ^ 32) :
    ∀ y ∈ mLocalItems f, y ≠ "" ∧ 2 + y.length ≤ Wat.margin := by
  intro y hy
  simp only [mLocalItems, locLocals, List.map_map, List.mem_map, List.mem_range,
    Function.comp] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  have hw := (DWatLayout.local_word (2 + j) (by have := DWatLayout.pow32_le; omega)).2
  have hv : (Wat.valType (tval f.t)).length = 3 := by cases f.t <;> rfl
  have hk : (Wat.optId (some (Convert.localName (2 + j)))) =
      [Wat.idx (.id (Convert.localName (2 + j)))] := rfl
  simp only [hk, Wat.paren, List.cons_append, List.nil_append]
  rw [String.intercalate_cons_of_ne_nil (by simp), String.intercalate_cons_of_ne_nil (by simp),
    String.intercalate_singleton]
  constructor
  · intro h
    have := congrArg String.length h
    simp at this
  · simp only [String.length_append]
    have : ("local" : String).length = 5 := rfl
    have : (" " : String).length = 1 := rfl
    have : ("(" : String).length = 1 := rfl
    have : (")" : String).length = 1 := rfl
    simp [Wat.margin]
    omega

/-- Body lines' tokens, for any word function. -/
theorem wbody_toks (W : Target.TInstr → List String) (is : List Target.TInstr) :
    ftoksOf (is.flatMap fun ins => flinePieces (W ins)) = elemToks (flatAtoms W is) := by
  simp only [ftoksOf, List.flatMap_assoc, flatAtoms, elemToks, List.map_flatMap]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.flatten_append] at ih ⊢
    rw [ih]
    have := fwordPieces_toks (W i)
    simp only [ftoksOf] at this
    simp [flinePieces, List.flatMap_append, FPiece.toks, this]
    clear this ih
    induction W i with
    | nil => rfl
    | cons w ws ih2 =>
      simp only [List.map_cons, List.flatten_cons]
      rw [← ih2]
      rfl

/-- The pieces of function `i`'s lines, for an index chunking `ics` of its declared locals. -/
def mFnPieces (i : Nat) (f : MFn) (name : String) (ics : List (List Nat)) : List FPiece :=
  headPieces i (kf f.t) name ++ ics.flatMap (chunkPieces f.t) ++
    f.body.flatMap (fun ins => flinePieces (mWords ins)) ++ [.rp, .nl]

theorem mFnPieces_wf (i : Nat) (f : MFn) (name : String) (ics : List (List Nat))
    (hi : PlainWord (Escape.idSpelling (Convert.funcName i))) (hn : name.toUTF8.size < 2 ^ 32)
    (hf : ∀ ins ∈ f.body, FlatAt 1 ins (mWords ins)) (hne : f.body ≠ [])
    (hc : ∀ c ∈ ics, c ≠ []) (hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20) :
    FWF (mFnPieces i f name ics) = true := by
  unfold mFnPieces
  have hb : FWF (f.body.flatMap fun ins => flinePieces (mWords ins)) = true :=
    FWF_flatMap _ _ fun ins hins =>
      ⟨flinePieces_wf _ (hf ins hins).ne
        fun w hw => fwordOK_of_plain ((hf ins hins).words w hw),
        by simp [flinePieces]⟩
  have hbne : (f.body.flatMap fun ins => flinePieces (mWords ins)) ≠ [] := by
    obtain ⟨ins, hins⟩ := List.exists_mem_of_ne_nil _ hne
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    simpa [flinePieces] using h ins hins
  have hcw : FWF (ics.flatMap (chunkPieces f.t)) = true :=
    FWF_flatMap _ _ fun c hc' => ⟨chunkPieces_wf f.t c (hc c hc')
      (fun k hkc => localWord_ok k (hk c hc' k hkc)), by simp [chunkPieces]⟩
  have htail : FWF ((f.body.flatMap fun ins => flinePieces (mWords ins)) ++
      [FPiece.rp, FPiece.nl]) = true := FWF_append _ _ hb rfl hbne
  rw [List.append_assoc, List.append_assoc]
  refine FWF_append _ _ (headPieces_wf i (kf f.t) name hi hn) ?_ (by simp [headPieces])
  by_cases hic : ics.flatMap (chunkPieces f.t) = []
  · rw [hic, List.nil_append]; exact htail
  · exact FWF_append _ _ hcw htail hic

theorem mFn_toks (i : Nat) (f : MFn) (name : String) (ics : List (List Nat))
    (hflat : ics.flatten = (List.range f.nl).map (2 + ·)) :
    ftoksOf (mFnPieces i f name ics) = toks (mFnTree i f name) := by
  rw [mFnTree, toks_listOf, elemToks_append, elemToks_append]
  have hh : ftoksOf (headPieces i (kf f.t) name) = .lp :: elemToks (mFnHead i f name) :=
    head_toks i (kf f.t) name
  simp only [mFnPieces, ftoksOf_append, hh, chunks_toks, hflat, wbody_toks, mLocalTrees,
    List.map_map]
  simp [ftoksOf, FPiece.toks, Function.comp_def]

/-- **One function**: its lines lex to its field tree. -/
theorem fn_lexOK (i : Nat) (f : MFn) (name : String) (hi : i < 2 ^ 32)
    (hn : name.toUTF8.size < 2 ^ 32) (hf : ∀ ins ∈ f.body, FlatAt 1 ins (mWords ins))
    (hne : f.body ≠ []) (hl : 2 + f.nl < 2 ^ 32) :
    LexOK (mFnLines i f name) [mFnTree i f name] := by
  obtain ⟨chunks, hfill, hflat, hcne⟩ := DWatLayout.fill_chunks 2 _ (localItems_fit f hl)
  obtain ⟨ics, hif, rfl, hine⟩ := chunks_of_map (dItem f.t) chunks _
    (by rw [hflat, mLocalItems_eq]) hcne
  have hfl : Wat.fillLines 1 (mLocalItems f) =
      (ics.map (List.map (dItem f.t))).map (fun c => (⟨1, " ".intercalate c⟩ : Wat.Line)) := by
    simp [Wat.fillLines, hfill, DWatLayout.J]
  have hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20 := by
    intro c hc k hkc
    have hm : k ∈ ics.flatten := List.mem_flatten.mpr ⟨c, hc, hkc⟩
    rw [hif] at hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hj
    have := DWatLayout.pow32_le
    omega
  have hw := KTreesWatLayout.call_word i (by have := DWatLayout.pow32_le; omega)
  refine ⟨mFnPieces i f name ics, ?_, mFnPieces_wf i f name ics hw.1 hn hf hne hine hk, ?_⟩
  · have hh : (([⟨0, firstText i (kf f.t) name⟩, ⟨1, sigText f.t⟩] : List Wat.Line).flatMap
        fun l => (l.render ++ "\n").toList) = fcharsOf (headPieces i (kf f.t) name) :=
      headLines_chars i (kf f.t) name
    unfold mFnLines
    rw [mhead_eq, hfl, List.flatMap_append, List.flatMap_append, List.flatMap_append, hh]
    simp only [List.flatMap_map, chunk_chars, line_chars]
    simp [mFnPieces, fcharsOf, FPiece.chars, Wat.Line.render, List.flatMap_assoc]
  · rw [mFn_toks i f name ics hif]
    simp [elemToks]

theorem fns_lexOK : ∀ L : List ((String × MFn) × Nat),
    (∀ x ∈ L, LexOK (mFnLines x.2 x.1.2 x.1.1) [mFnTree x.2 x.1.2 x.1.1]) →
    LexOK (L.flatMap fun x => mFnLines x.2 x.1.2 x.1.1) (L.map fun x => mFnTree x.2 x.1.2 x.1.1)
  | [], _ => lexOK_nil
  | x :: L, h => by
    rw [List.flatMap_cons, List.map_cons, ← List.singleton_append]
    exact (h x List.mem_cons_self).append
      (fns_lexOK L fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The document's trees. -/
def mTrees (fs : List (String × MFn)) : List SExp :=
  kTypeTree .i32 :: kTypeTree .i64 :: fs.zipIdx.map fun (p, i) => mFnTree i p.2 p.1

/-- **The whole text** lexes to the document's trees. -/
theorem multi_lexOK (fs : List (String × MFn)) (hlen : fs.length < 2 ^ 32)
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hne : ∀ p ∈ fs, p.2.body ≠ []) (hl : ∀ p ∈ fs, 2 + p.2.nl < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    LexOK (multiWatLines fs) (mTrees fs) := by
  have hfns := fns_lexOK fs.zipIdx fun x hx => by
    obtain ⟨⟨p, i⟩, rfl⟩ : ∃ y, x = y := ⟨x, rfl⟩
    have hp : p ∈ fs := List.fst_mem_of_mem_zipIdx hx
    have hi : i < fs.length := by
      have := List.mem_zipIdx' hx
      omega
    exact fn_lexOK i p.2 p.1 (by omega) (hn p hp) (hf p hp) (hne p hp) (hl p hp)
  have h := (lexOK_type .i32).append ((lexOK_type .i64).append hfns)
  rw [← List.append_assoc] at h
  exact h

/-! ## The reader -/

theorem lex_multi (fs : List (String × MFn)) (hlen : fs.length < 2 ^ 32)
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hne : ∀ p ∈ fs, p.2.body ≠ []) (hl : ∀ p ∈ fs, 2 + p.2.nl < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    lexGoFull .core3 ((multiWatText fs).toList.length + 1) (multiWatText fs).toList =
      some (elemToks (mTrees fs)) := by
  obtain ⟨P, hc, hw, ht⟩ := multi_lexOK fs hlen hf hne hl hn
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have hchars : (multiWatText fs).toList = fcharsOf P := by
    rw [multiWatText, toList_join_map, hc]
  have h := lexFull_pieces P hw [] [] 1 hnil
  rw [hchars]
  have := h ((fcharsOf P).length + 1) (by omega)
  simpa [ht] using this

theorem proper_fn (i : Nat) (f : MFn) (name : String) :
    OpTreeWaxLex.Proper (mFnTree i f name) := by
  refine .list ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [mFnHead, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .atom _
      · exact .atom _
      all_goals
        refine .list ?_
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> exact .atom _
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      refine .list ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact .atom _
  · simp only [flatAtoms, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, w, _, rfl⟩ := hx
    exact .atom _

theorem bracket_multi (fs : List (String × MFn)) :
    bracketExec? (elemToks (mTrees fs)) = some (doc (mTrees fs)) := by
  have hp : ∀ x ∈ mTrees fs, OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [mTrees, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨⟨p, i⟩, -, rfl⟩
    · exact proper_type _
    · exact proper_type _
    · exact proper_fn i p.2 p.1
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks (mTrees fs)).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the multi-function text with declared locals.** -/
theorem sexpWatFullExec_multiWatText (fs : List (String × MFn)) (hlen : fs.length < 2 ^ 32)
    (hf : ∀ p ∈ fs, ∀ ins ∈ p.2.body, FlatAt 1 ins (mWords ins))
    (hne : ∀ p ∈ fs, p.2.body ≠ []) (hl : ∀ p ∈ fs, 2 + p.2.nl < 2 ^ 32)
    (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    sexpWatFullExec? .core3 (multiWatText fs) = some (multiDoc fs) := by
  have hlx := lex_multi fs hlen hf hne hl hn
  have hb := bracket_multi fs
  have hfull : sexpWat .core3 (multiWatText fs) (doc (mTrees fs)) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hlx, bracketExec?_sound hb⟩
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (multiWatText fs) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
    rfl
  | none =>
    simp only [hlx, Option.bind_some, hb]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatLex

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatLayout
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the full lexer on Wax's declared-local `.plain` text, for every chunking -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatLex
open Silmaril.Formats.SExpEncoding.Wat.Render

/-! ## Chunkings of a mapped list -/

/-- A chunking of `xs.map g` is the image of a chunking of `xs`. -/
theorem chunks_of_map {α : Type} (g : α → String) :
    ∀ (chunks : List (List String)) (xs : List α), chunks.flatten = xs.map g →
      (∀ c ∈ chunks, c ≠ []) →
      ∃ ics : List (List α), ics.flatten = xs ∧ chunks = ics.map (List.map g) ∧
        ∀ c ∈ ics, c ≠ []
  | [], xs, h, _ => ⟨[], by simpa using (List.map_eq_nil_iff.mp h.symm), rfl, by simp⟩
  | c :: cs, xs, h, hne => by
    rw [List.flatten_cons] at h
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp h.symm
    obtain ⟨ics, hf, hc, hn⟩ := chunks_of_map g cs l2 h2.symm
      (fun d hd => hne d (List.mem_cons_of_mem _ hd))
    refine ⟨l1 :: ics, by simp [hf], by simp [hc, h1], ?_⟩
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · intro e; subst e; exact hne c (by simp) (by simp [← h1])
    · exact hn d hd

/-! ## Pieces -/

/-- The local `x_k`'s item `(local $x_k T)`. -/
def localPieces (t : Silmaril.Wasm.IntType) (k : Nat) : List FPiece :=
  [.lp, .word "local", .sp, .word ("$" ++ Convert.localName k), .sp, .word (typeWord t), .rp]

/-- Items separated by single spaces. -/
def itemsPieces (t : Silmaril.Wasm.IntType) : List Nat → List FPiece
  | [] => []
  | [k] => localPieces t k
  | k :: ks => localPieces t k ++ .sp :: itemsPieces t ks

/-- One line of local items at depth `1`. -/
def chunkPieces (t : Silmaril.Wasm.IntType) (ks : List Nat) : List FPiece :=
  [.sp, .sp] ++ itemsPieces t ks ++ [.nl]

/-- The type field's line. -/
def dTypePieces (t : Silmaril.Wasm.IntType) : List FPiece :=
  let T := FPiece.word (typeWord t)
  [.lp, .word "type", .sp, .word "$t_0", .sp, .lp, .word "func", .sp, .lp, .word "param", .sp, T,
    .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .rp, .rp, .nl]

/-- The function's two head lines. -/
def dHeadPieces (t : Silmaril.Wasm.IntType) : List FPiece :=
  let T := FPiece.word (typeWord t)
  [.lp, .word "func", .sp, .word "$f_0", .sp, .lp, .word "export", .sp, .qstr "run".toUTF8, .rp,
    .sp, .lp, .word "type", .sp, .word "$t_0", .rp, .nl,
   .sp, .sp, .lp, .word "param", .sp, .word "$x_0", .sp, T, .rp, .sp, .lp, .word "param", .sp,
    .word "$x_1", .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

/-- All pieces, for an index chunking `ics` of the declared locals. -/
def dAllPieces (f : DFn) (ics : List (List Nat)) : List FPiece :=
  dTypePieces f.t ++ dHeadPieces f.t ++ ics.flatMap (chunkPieces f.t) ++
    (dTcode f).flatMap (fun ins => flinePieces (dWords ins)) ++ [.rp, .nl]

/-! ## Characters -/

theorem type_chars (t : Silmaril.Wasm.IntType) :
    ((Wat.recLines 0 (dTypeRec t)).flatMap fun l => (l.render ++ "\n").toList) =
      fcharsOf (dTypePieces t) := by
  cases t <;> decide

theorem head_chars (t : Silmaril.Wasm.IntType) :
    ((Wat.funcHeadLines 0 dHead (Wat.sigItems (dTypeUse t))).flatMap
      fun l => (l.render ++ "\n").toList) = fcharsOf (dHeadPieces t) := by
  cases t <;> decide

/-- The printed item of local `x_k` at type `t`. -/
def dItem (t : Silmaril.Wasm.IntType) (k : Nat) : String :=
  Wat.paren ("local" :: Wat.optId (some (Convert.localName k)) ++ [Wat.valType (tval t)])

theorem dLocalItems_eq (f : DFn) :
    dLocalItems f = ((List.range f.nl).map (2 + ·)).map (dItem f.t) := by
  simp [dLocalItems, dLocals, dItem, Function.comp_def]

theorem localName_ne (k : Nat) : (Convert.localName k).toList ≠ [] := by
  simp [Convert.localName]

theorem localName_valid (k : Nat) : Escape.isValidIdentifier (Convert.localName k) = true := by
  have hall : ∀ c ∈ (Convert.localName k).toList, IsIdChar c := by
    rw [DWatLayout.localName_chars]; intro c hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact KTreesWatLayout.digits_id k c hc
  simp only [Escape.isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true]
  refine ⟨localName_ne k, fun c hc => ?_⟩
  simp [Escape.isIdChar, hall c hc]

theorem idSpelling_localName (k : Nat) :
    Escape.idSpelling (Convert.localName k) = "$" ++ Convert.localName k := by
  simp [Escape.idSpelling, localName_valid k]

theorem valType_tval (t : Silmaril.Wasm.IntType) : Wat.valType (tval t) = typeWord t := by
  cases t <;> rfl

theorem item_chars (t : Silmaril.Wasm.IntType) (k : Nat) :
    (dItem t k).toList = fcharsOf (localPieces t k) := by
  simp [dItem, Wat.optId, Wat.paren, idSpelling_localName, valType_tval, localPieces, fcharsOf,
    FPiece.chars, String.intercalate_cons_of_ne_nil, String.toList_append]

theorem items_chars (t : Silmaril.Wasm.IntType) :
    ∀ ks : List Nat, (" ".intercalate (ks.map (dItem t))).toList = fcharsOf (itemsPieces t ks)
  | [] => rfl
  | [k] => by simp [itemsPieces, item_chars]
  | k :: k' :: ks => by
    rw [List.map_cons, String.intercalate_cons_of_ne_nil (by simp)]
    show _ = fcharsOf (localPieces t k ++ .sp :: itemsPieces t (k' :: ks))
    have ih := items_chars t (k' :: ks)
    simp only [String.toList_append, ih, item_chars]
    simp [fcharsOf, FPiece.chars]

theorem chunk_chars (t : Silmaril.Wasm.IntType) (ks : List Nat) :
    ((⟨1, " ".intercalate (ks.map (dItem t))⟩ : Wat.Line).render ++ "\n").toList =
      fcharsOf (chunkPieces t ks) := by
  simp only [chunkPieces, fcharsOf_append, Wat.Line.render]
  rw [← items_chars]
  simp [fcharsOf, FPiece.chars]

theorem text_chars (f : DFn) (ics : List (List Nat)) :
    (dWatText f (ics.map (List.map (dItem f.t)))).toList = fcharsOf (dAllPieces f ics) := by
  rw [dWatText, toList_join_map, dWatLines]
  simp only [List.flatMap_append, type_chars, head_chars, List.flatMap_map, chunk_chars,
    line_chars]
  simp [dAllPieces, fcharsOf, FPiece.chars, Wat.Line.render, List.flatMap_assoc]

/-! ## Well-formedness -/

theorem dTypePieces_wf (t : Silmaril.Wasm.IntType) : FWF (dTypePieces t) = true := by
  cases t <;> decide

theorem dHeadPieces_wf (t : Silmaril.Wasm.IntType) : FWF (dHeadPieces t) = true := by
  cases t <;> decide

theorem localWord_ok (k : Nat) (hk : k < 10 ^ 20) :
    fwordOK ("$" ++ Convert.localName k) = true := by
  have h := (DWatLayout.local_word k hk).1
  simp only [Wat.idx, idSpelling_localName] at h
  exact fwordOK_of_plain h

theorem localPieces_wf (t : Silmaril.Wasm.IntType) (k : Nat)
    (hk : fwordOK ("$" ++ Convert.localName k) = true)
    (r : FPiece) (rs : List FPiece) (hr : FWF (r :: rs) = true) :
    FWF (localPieces t k ++ r :: rs) = true := by
  simp only [localPieces, List.cons_append, List.nil_append, FWF, fpairOK, hk, hr,
    Bool.and_true, Bool.true_and]
  cases t <;> decide

theorem itemsPieces_wf (t : Silmaril.Wasm.IntType) :
    ∀ ks : List Nat, ks ≠ [] → (∀ k ∈ ks, fwordOK ("$" ++ Convert.localName k) = true) →
      ∀ (q : FPiece) (qs : List FPiece), FWF (q :: qs) = true → q.follows = true →
        FWF (itemsPieces t ks ++ q :: qs) = true
  | [], h, _, _, _, _, _ => absurd rfl h
  | [k], _, hk, q, qs, hr, hf => by
    simpa [itemsPieces] using localPieces_wf t k (hk k (by simp)) q qs hr
  | k :: k' :: ks, _, hk, q, qs, hr, hf => by
    have ih := itemsPieces_wf t (k' :: ks) (by simp) (fun x hx => hk x (by simp_all)) q qs hr hf
    have hv : ∃ r rs, itemsPieces t (k' :: ks) ++ q :: qs = r :: rs := by
      cases ks <;> exact ⟨_, _, rfl⟩
    obtain ⟨r, rs, hv⟩ := hv
    rw [hv] at ih
    show FWF ((localPieces t k ++ .sp :: itemsPieces t (k' :: ks)) ++ q :: qs) = true
    rw [List.append_assoc, List.cons_append, hv]
    refine localPieces_wf t k (hk k (by simp)) .sp (r :: rs) ?_
    simp only [FWF, fpairOK, Bool.true_and]
    exact ih

theorem chunkPieces_wf (t : Silmaril.Wasm.IntType) (ks : List Nat) (hne : ks ≠ [])
    (hk : ∀ k ∈ ks, fwordOK ("$" ++ Convert.localName k) = true) :
    FWF (chunkPieces t ks) = true := by
  have h := itemsPieces_wf t ks hne hk .nl [] rfl rfl
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hv : ∃ r rs, itemsPieces t (c :: cs) ++ [FPiece.nl] = r :: rs := by
    cases cs <;> exact ⟨_, _, rfl⟩
  obtain ⟨r, rs, hv⟩ := hv
  simp only [chunkPieces, List.cons_append, List.nil_append]
  rw [hv] at h ⊢
  simp only [FWF, fpairOK, Bool.and_eq_true]
  exact ⟨trivial, trivial, h⟩

theorem dAllPieces_wf (f : DFn) (ics : List (List Nat)) (hne : ∀ c ∈ ics, c ≠ [])
    (hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20) : FWF (dAllPieces f ics) = true := by
  unfold dAllPieces
  have hb : FWF ((dTcode f).flatMap fun ins => flinePieces (dWords ins)) = true :=
    FWF_flatMap _ _ fun ins hins =>
      ⟨flinePieces_wf _ (DWatLayout.flatAt_dTcode f ins hins).ne
        fun w hw => fwordOK_of_plain ((DWatLayout.flatAt_dTcode f ins hins).words w hw),
        by simp [flinePieces]⟩
  have hbne : ((dTcode f).flatMap fun ins => flinePieces (dWords ins)) ≠ [] := by
    obtain ⟨ins, hins⟩ := List.exists_mem_of_ne_nil _ (DWatLayout.dTcode_ne f)
    intro h
    rw [List.flatMap_eq_nil_iff] at h
    simpa [flinePieces] using h ins hins
  have hc : FWF (ics.flatMap (chunkPieces f.t)) = true :=
    FWF_flatMap _ _ fun c hc => ⟨chunkPieces_wf f.t c (hne c hc)
      (fun k hkc => localWord_ok k (hk c hc k hkc)), by simp [chunkPieces]⟩
  have htail : FWF (((dTcode f).flatMap fun ins => flinePieces (dWords ins)) ++
      [FPiece.rp, FPiece.nl]) = true := FWF_append _ _ hb rfl hbne
  have hth : FWF (dTypePieces f.t ++ dHeadPieces f.t) = true :=
    FWF_append _ _ (dTypePieces_wf _) (dHeadPieces_wf _) (by simp [dTypePieces])
  rw [List.append_assoc, List.append_assoc]
  refine FWF_append _ _ hth ?_ (by simp [dTypePieces])
  by_cases hic : ics.flatMap (chunkPieces f.t) = []
  · rw [hic, List.nil_append]; exact htail
  · exact FWF_append _ _ hc htail hic

/-! ## Tokens -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex (toks_listOf elemToks_append
  brackets brackets_elems)

theorem dType_toks (t : Silmaril.Wasm.IntType) : ftoksOf (dTypePieces t) = toks (dTypeTree t) := by
  cases t <;> decide

theorem dHead_toks (t : Silmaril.Wasm.IntType) :
    ftoksOf (dHeadPieces t) = .lp :: elemToks (dFnHead t) := by
  cases t <;> decide

theorem local_toks (t : Silmaril.Wasm.IntType) (k : Nat) :
    ftoksOf (localPieces t k) = toks (dLocalTree t k) := by
  have h1 := classify_dollar (Convert.localName k) (localName_ne k)
  have hty : classify (typeWord t).toList = .sym (typeWord t) :=
    classify_lit _ (by cases t <;> decide)
  have hl : classify "local".toList = .sym "local" := classify_lit _ (by decide)
  simp only [localPieces, dLocalTree, ftoksOf, List.flatMap_cons, List.flatMap_nil, FPiece.toks,
    toks_listOf, elemToks, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, h1,
    hty, hl]
  simp [toks]

theorem items_toks (t : Silmaril.Wasm.IntType) :
    ∀ ks : List Nat, ftoksOf (itemsPieces t ks) = elemToks (ks.map (dLocalTree t))
  | [] => rfl
  | [k] => by simp [itemsPieces, local_toks, elemToks]
  | k :: k' :: ks => by
    show ftoksOf (localPieces t k ++ .sp :: itemsPieces t (k' :: ks)) = _
    rw [ftoksOf_append, local_toks]
    have ih := items_toks t (k' :: ks)
    simp only [ftoksOf, List.flatMap_cons, FPiece.toks, List.nil_append] at ih ⊢
    rw [ih]
    simp [elemToks]

theorem chunk_toks (t : Silmaril.Wasm.IntType) (ks : List Nat) :
    ftoksOf (chunkPieces t ks) = elemToks (ks.map (dLocalTree t)) := by
  simp only [chunkPieces, ftoksOf_append, items_toks]
  simp [ftoksOf, FPiece.toks]

theorem chunks_toks (t : Silmaril.Wasm.IntType) (ics : List (List Nat)) :
    ftoksOf (ics.flatMap (chunkPieces t)) = elemToks (ics.flatten.map (dLocalTree t)) := by
  induction ics with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, ftoksOf_append, chunk_toks, ih, List.flatten_cons, List.map_append]
    simp [elemToks]

theorem dbody_toks (is : List Target.TInstr) :
    ftoksOf (is.flatMap fun ins => flinePieces (dWords ins)) = elemToks (flatAtoms dWords is) := by
  simp only [ftoksOf, List.flatMap_assoc, flatAtoms, elemToks, List.map_flatMap]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.flatten_append] at ih ⊢
    rw [ih]
    have := fwordPieces_toks (dWords i)
    simp only [ftoksOf] at this
    simp [flinePieces, List.flatMap_append, FPiece.toks, this]
    clear this ih
    induction dWords i with
    | nil => rfl
    | cons w ws ih2 =>
      simp only [List.map_cons, List.flatten_cons]
      rw [← ih2]
      rfl

theorem fn_toks (f : DFn) :
    toks (dFnTree f) = .lp :: (elemToks (dFnHead f.t) ++
      (elemToks ((List.range f.nl).map (fun j => dLocalTree f.t (2 + j))) ++
        (elemToks (flatAtoms dWords (dTcode f)) ++ [.rp]))) := by
  rw [dFnTree, toks_listOf, elemToks_append, elemToks_append]
  simp

theorem all_toks (f : DFn) (ics : List (List Nat))
    (hflat : ics.flatten = (List.range f.nl).map (2 + ·)) :
    ftoksOf (dAllPieces f ics) = elemToks [dTypeTree f.t, dFnTree f] := by
  have he : elemToks [dTypeTree f.t, dFnTree f] = toks (dTypeTree f.t) ++ toks (dFnTree f) := by
    simp [elemToks]
  rw [he, fn_toks]
  simp only [dAllPieces, ftoksOf_append, dType_toks, dHead_toks, chunks_toks, hflat, dbody_toks,
    List.map_map]
  simp [ftoksOf, FPiece.toks, Function.comp_def]

/-! ## The document -/

theorem lex_text (f : DFn) (ics : List (List Nat))
    (hflat : ics.flatten = (List.range f.nl).map (2 + ·)) (hne : ∀ c ∈ ics, c ≠ []) :
    lexGoFull .core3 ((dWatText f (ics.map (List.map (dItem f.t)))).toList.length + 1)
      (dWatText f (ics.map (List.map (dItem f.t)))).toList =
      some (elemToks [dTypeTree f.t, dFnTree f]) := by
  have hnil : ∀ m ≥ 1, lexGoFull .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have hk : ∀ c ∈ ics, ∀ k ∈ c, k < 10 ^ 20 := by
    intro c hc k hkc
    have hm : k ∈ ics.flatten := List.mem_flatten.mpr ⟨c, hc, hkc⟩
    rw [hflat] at hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hj
    have := f.bounded
    have := DWatLayout.pow32_le
    omega
  have h := lexFull_pieces (dAllPieces f ics) (dAllPieces_wf f ics hne hk) [] [] 1 hnil
  rw [text_chars]
  have := h ((fcharsOf (dAllPieces f ics)).length + 1) (by omega)
  simpa [all_toks f ics hflat] using this

theorem proper_type (t : Silmaril.Wasm.IntType) :
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper (dTypeTree t) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl)
    · exact .atom _
    · refine .list ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl | rfl) <;> exact .atom _
    · refine .list ?_; simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> exact .atom _

theorem proper_fn (f : DFn) :
    Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper (dFnTree f) := by
  refine .list ?_
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [dFnHead, List.mem_cons, List.not_mem_nil, or_false] at hx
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

theorem bracket_trees (f : DFn) :
    bracketExec? (elemToks [dTypeTree f.t, dFnTree f]) = some (dDoc f) := by
  have hp : ∀ x ∈ [dTypeTree f.t, dFnTree f],
      Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Proper x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact proper_type _
    · exact proper_fn f
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [dTypeTree f.t, dFnTree f]).length + 1) (by omega)
  simp only [List.append_nil] at this
  simp only [bracketExec?, treesExec?, this]
  rfl

/-- **The production reader on the declared-local text, for every chunking.** -/
theorem sexpWatFullExec_dWatText (f : DFn) (chunks : List (List String))
    (hflat : chunks.flatten = dLocalItems f) (hne : ∀ c ∈ chunks, c ≠ []) :
    sexpWatFullExec? .core3 (dWatText f chunks) = some (dDoc f) := by
  obtain ⟨ics, hif, rfl, hine⟩ := chunks_of_map (dItem f.t) chunks _
    (by rw [hflat, dLocalItems_eq]) hne
  have hl := lex_text f ics hif hine
  have hb := bracket_trees f
  have hfull : sexpWat .core3 (dWatText f (ics.map (List.map (dItem f.t)))) (dDoc f) :=
    ⟨_, lexGoFull_sound .core3 _ _ _ hl, bracketExec?_sound hb⟩
  unfold sexpWatFullExec?
  cases hbyte : sexpWatByteExec? .core3 (dWatText f (ics.map (List.map (dItem f.t)))) with
  | some tree =>
    have h1 := sexpWat_of_byteExec hbyte
    have := sexpWat_functional .core3 h1 hfull
    simp only [this]
  | none =>
    simp only [hl, Option.bind_some, hb]

/-- **The same for whatever text the native printer returns on `dLowered f`.** -/
theorem sexpWatFullExec_renderModule_dLowered (f : DFn) {s : String}
    (hs : Wat.renderModule .plain (dLowered f) = .ok s) :
    sexpWatFullExec? .core3 s = some (dDoc f) := by
  obtain ⟨chunks, hflat, hne, hr⟩ := DWatLayout.renderModule_dLowered f
  rw [hr, Except.ok.injEq] at hs
  subst hs
  exact sexpWatFullExec_dWatText f chunks hflat hne

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatLex

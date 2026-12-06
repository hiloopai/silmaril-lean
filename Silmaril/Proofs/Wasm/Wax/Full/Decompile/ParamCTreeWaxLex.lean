module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
public import Silmaril.Formats.SExp.WatRender.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc

@[expose] public section

/-! # Proofs: the production lexer reads Wax's rendering of a lowered constant tree

The piece lexer `lex_pieces`, the header pieces, the parameter and operator lines, and the
bracketing lemmas are `OpTreeWaxLex`'s. New here:
* the signed decimal spelling is a nonempty word of identifier characters (`spelling_wordOK`,
  from `CTreeWaxText`'s public `intSpelling_chars`: digits after an optional `-`), and
  `classify` reads it as a plain `sym` atom, never a `$` identifier (`spelling_classify`);
* a constant's line is the pieces `␣␣ t.const ␣ s ⏎` (`const_chars`), well formed (`const_wf`),
  with tokens `t.const` and `s` (`const_toks`);
* an operator's printed mnemonic is the cursor's keyword (`OpTreeWaxFunc.mnemonic_eq`), so the
  body's tokens are exactly `c.srcToks` (`cbody_toks`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open OpTreeWaxLex

/-! ## The signed decimal spelling is an identifier-character word -/

theorem idChar_of_digit {c : Char} (h : c.isDigit = true) : IsIdChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Or.inl ⟨h.1, h.2⟩

theorem spelling_wordOK {N : Nat} (b : BitVec N) :
    wordOK (Decompile.Literal.intSpelling b) = true := by
  unfold wordOK
  refine decide_eq_true ⟨(intSpelling_chars b).1, fun c hc => ?_⟩
  rcases (intSpelling_chars b).2 c hc with h | rfl
  · exact idChar_of_digit h
  · decide

theorem spelling_classify {N : Nat} (b : BitVec N) :
    classify (Decompile.Literal.intSpelling b).toList = .sym (Decompile.Literal.intSpelling b) := by
  have hc := (intSpelling_chars b).2
  unfold classify
  split
  · rename_i c d ds h
    have hd : c ≠ '$' := by
      rcases hc c (by rw [h]; exact List.mem_cons_self) with h1 | h1
      · intro e; subst e; simp at h1
      · intro e; rw [h1] at e; cases e
    simp only [hd, ↓reduceIte, String.ofList_toList]
  · rw [String.ofList_toList]

/-! ## The text as pieces -/

def cinstrPieces : TInstr → List Piece
  | .const (.i32 s) => [.sp, .sp, .word "i32.const", .sp, .word s, .nl]
  | .const (.i64 s) => [.sp, .sp, .word "i64.const", .sp, .word s, .nl]
  | i => instrPieces i

def callPieces (t : Silmaril.Wasm.IntType) (c : CTree t) : List Piece :=
  headerPieces t ++ c.tcode.flatMap cinstrPieces ++ [.rp, .nl]

theorem const_chars (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    ((bodyLine (.const (tconst t b))).render ++ "\n").toList =
      charsOf (cinstrPieces (.const (tconst t b))) := by
  cases t <;>
  simp [tconst, bodyLine, Wat.plain, Wat.const, Wat.Line.render, cinstrPieces, charsOf,
    Piece.chars, List.replicate, Except.toOption, pure, Except.pure, String.toList_append]

theorem cbody_chars {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, (c.tcode.flatMap fun i => ((bodyLine i).render ++ "\n").toList) =
      charsOf (c.tcode.flatMap cinstrPieces)
  | .param k => by
    simp only [CTree.tcode, List.flatMap_cons, List.flatMap_nil, List.append_nil, leaf_chars k]
    rfl
  | .lit b => by
    simp only [CTree.tcode, List.flatMap_cons, List.flatMap_nil, List.append_nil, const_chars]
  | .bin o a b => by
    simp only [CTree.tcode, List.flatMap_append, cbody_chars a, cbody_chars b,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, charsOf]
    rw [op_chars]
    rfl

theorem ctreeWaxText_chars (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (ctreeWaxText t c).toList = charsOf (callPieces t c) := by
  rw [ctreeWaxText, toList_join_map, ctreeWaxLines, List.flatMap_append, List.flatMap_append,
    header_chars, List.flatMap_map, cbody_chars]
  simp [callPieces, charsOf, Wat.Line.render, Piece.chars]

/-! ## Well-formedness -/

theorem const_wf (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    WF (cinstrPieces (.const (tconst t b))) = true := by
  have hw := spelling_wordOK b
  cases t <;> simp [tconst, cinstrPieces, WF, pairOK, Piece.follows, isWs, hw] <;> decide

theorem cbody_wf {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, WF (c.tcode.flatMap cinstrPieces) = true ∧
      c.tcode.flatMap cinstrPieces ≠ [] ∧
      (c.tcode.flatMap cinstrPieces).getLast?.map isWs = some true
  | .param k => by
    refine ⟨by simpa [CTree.tcode, cinstrPieces] using instr_wf_leaf k,
      by simp [CTree.tcode, cinstrPieces, instrPieces], ?_⟩
    simp [CTree.tcode, cinstrPieces, instrPieces, isWs]
  | .lit b => by
    refine ⟨by simpa [CTree.tcode] using const_wf t b, ?_, ?_⟩ <;>
      cases t <;> simp [CTree.tcode, tconst, cinstrPieces, isWs]
  | .bin o a b => by
    obtain ⟨wa, na, la⟩ := cbody_wf a
    obtain ⟨wb, nb, lb⟩ := cbody_wf b
    have wo : WF (cinstrPieces (.binOp (tnum t o))) = true := instr_wf_op t o
    simp only [CTree.tcode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨WF_append _ _ (WF_append _ _ wa wb na la nb) wo (by simp [na]) (by
      rw [List.getLast?_append_of_ne_nil _ nb]; exact lb)
      (by simp [cinstrPieces, instrPieces]), by simp [na], ?_⟩
    simp [cinstrPieces, instrPieces, isWs]

theorem callPieces_wf (t : Silmaril.Wasm.IntType) (c : CTree t) :
    WF (callPieces t c) = true := by
  obtain ⟨wb, nb, lb⟩ := cbody_wf c
  have wh : WF (headerPieces t) = true := by cases t <;> decide
  have lh : (headerPieces t).getLast?.map isWs = some true := by cases t <;> decide
  unfold callPieces
  refine WF_append _ _ (WF_append _ _ wh wb (by cases t <;> decide) lh nb) (by decide)
    (by simp [nb]) ?_ (by simp)
  rw [List.getLast?_append_of_ne_nil _ nb]; exact lb

/-! ## Tokens -/

theorem const_toks (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    toksOf (cinstrPieces (.const (tconst t b))) = elemToks (CTree.lit (t := t) b).srcToks := by
  have hc := spelling_classify b
  cases t <;>
  simp [tconst, cinstrPieces, toksOf, Piece.toks, CTree.srcToks, constKw, elemToks, toks, hc] <;>
  rfl

theorem cop_toks (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    toksOf (cinstrPieces (.binOp (tnum t o))) =
      elemToks [.atom (.sym (opKeyword t o))] := by
  have h := op_toks t o
  rw [show cinstrPieces (.binOp (tnum t o)) = instrPieces (.binOp (tnum t o)) from rfl, h]
  simp [instrAtoms, OpTreeWaxFunc.mnemonic_eq]

theorem cbody_toks {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, toksOf (c.tcode.flatMap cinstrPieces) = elemToks c.srcToks
  | .param k => by
    simpa [CTree.tcode, CTree.srcToks, toksOf, cinstrPieces, instrAtoms] using leaf_toks k
  | .lit b => by
    simpa [CTree.tcode, toksOf] using const_toks t b
  | .bin o a b => by
    have ha := cbody_toks a
    have hb := cbody_toks b
    have ho := cop_toks t o
    simp only [CTree.srcToks, toksOf, CTree.tcode, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, elemToks_append] at ha hb ho ⊢
    rw [ha, hb, ho]

theorem callPieces_toks (t : Silmaril.Wasm.IntType) (c : CTree t) :
    toksOf (callPieces t c) = elemToks [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)] := by
  have hb := cbody_toks c
  simp only [toksOf] at hb
  simp only [callPieces, toksOf, List.flatMap_append, elemToks, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, toks_listOf]
  have hh := header_toks t
  simp only [toksOf] at hh
  rw [hh, hb]
  simp [elemToks, Piece.toks, List.append_assoc]

theorem srcToks_atoms {t : Silmaril.Wasm.IntType} :
    ∀ (c : CTree t), ∀ x ∈ c.srcToks, ∃ a, x = .atom a
  | .param k, x, hx => by
    simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  | .lit b, x, hx => by
    simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  | .bin o a b, x, hx => by
    simp only [CTree.srcToks, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | rfl
    · exact srcToks_atoms a x hx
    · exact srcToks_atoms b x hx
    · exact ⟨_, rfl⟩

/-! ## The endpoint -/

theorem sexpWatExec_ctreeWaxText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    sexpWatExec? .core3 (ctreeWaxText t c) = some (ctreeWaxTree t c) := by
  unfold sexpWatExec? lexExec?
  rw [ctreeWaxText_chars]
  have hnil : ∀ m ≥ 1, lexGo .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have hl := lex_pieces (callPieces t c) (callPieces_wf t c) [] [] 1 hnil
    ((charsOf (callPieces t c)).length + 1) (by simp; omega)
  rw [List.append_nil] at hl
  rw [hl, List.append_nil, callPieces_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)], OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_head t x hx
      · exact proper_atoms _ (srcToks_atoms c) x hx
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)]).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem sexpWatFullExec_ctreeWaxText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    sexpWatFullExec? .core3 (ctreeWaxText t c) = some (ctreeWaxTree t c) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_ctreeWaxText t c))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Defs

@[expose] public section

/-! # Proofs: the header lexer prefix property, and bracketing at production fuel

* The header is `OpTreeWaxLex`'s `headerPieces t` (`header_chars`), which are well formed. So
  `lex_pieces` gives the prefix property `lex_headerText` for both integer types, with tokens
  `header_toks`.
* For a flat body, the whole module text then lexes, at `lexExec?`'s own fuel, to the
  tokens of `[waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]`. Those tokens
  bracket, at `treesExec?`'s own fuel, by `brackets_elems`: every piece is `Proper`, since the
  type tree and the head are (`proper_typeTree`, `proper_head`) and the body is atoms.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open OpTreeWaxLex

theorem headerText_chars (t : Silmaril.Wasm.IntType) :
    (headerText t).toList = charsOf (headerPieces t) := by
  rw [headerText, toList_join_map]; exact header_chars t

theorem lex_headerText (t : Silmaril.Wasm.IntType) (R : Chars) (ts : List Tok) (N : Nat)
    (hR : ∀ m ≥ N, lexGo .core3 m R = some ts) :
    ∀ m ≥ N + (headerText t).length,
      lexGo .core3 m ((headerText t).toList ++ R) = some (headerToks t ++ ts) := by
  intro m hm
  have wh : WF (headerPieces t) = true := by cases t <;> decide
  have := lex_pieces _ wh R ts N hR m (by rw [← headerText_chars, String.length_toList]; exact hm)
  rw [headerText_chars, this, header_toks]
  rfl

theorem doc_toks (t : Silmaril.Wasm.IntType) (xs : List SExp) :
    headerToks t ++ (elemToks xs ++ [.rp]) =
      elemToks [waxTypeTree t, listOf (waxFuncHead t ++ xs)] := by
  simp [headerToks, elemToks, toks_listOf, List.append_assoc]

theorem sexpWatExec_oneFuncText (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatExec? .core3 (oneFuncText t s) =
      some (doc [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]) := by
  unfold sexpWatExec? lexExec?
  have hlen : (oneFuncText t s).toList.length = (headerText t).length + s.length + 2 := by
    simp [oneFuncText, String.length_toList]; omega
  have hl := lex_oneFuncText_of t words is h hs (headerToks t) (headerText t).length
    (fun R ts N hR => lex_headerText t R ts N hR) ((oneFuncText t s).toList.length + 1)
    (by omega)
  rw [hl, doc_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)],
      OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_head t x hx
      · simp only [flatAtoms, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, _, w, _, rfl⟩ := hx
        exact .atom _
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]).length + 1)
    (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem sexpWatFullExec_oneFuncText (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatFullExec? .core3 (oneFuncText t s) =
      some (doc [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_oneFuncText t words is h hs))

/-! ## Both families: the actual native rendering lexes and brackets -/

theorem sexpWatFullExec_renderModule_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree)
    {txt : String} (h : Wat.renderModule .plain (treeLowered t e) = .ok txt) :
    sexpWatFullExec? .core3 txt = some (waxTree t e) := by
  rw [renderModule_treeLowered_flat] at h
  cases h
  have hf := flatAt_optree 1 (by omega) t e
  refine (sexpWatFullExec_oneFuncText t straightWords _ hf
    (renderInstrs_flat 1 straightWords _ hf)).trans ?_
  rw [flatAtoms_optree]
  rfl

theorem sexpWatFullExec_renderModule_ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t)
    {txt : String} (h : Wat.renderModule .plain (ctreeLowered t c) = .ok txt) :
    sexpWatFullExec? .core3 txt = some (ctreeWaxTree t c) := by
  rw [renderModule_ctreeLowered_flat] at h
  cases h
  have hf := flatAt_ctree 1 (by omega) c
  refine (sexpWatFullExec_oneFuncText t straightWords _ hf
    (renderInstrs_flat 1 straightWords _ hf)).trans ?_
  rw [flatAtoms_ctree]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex

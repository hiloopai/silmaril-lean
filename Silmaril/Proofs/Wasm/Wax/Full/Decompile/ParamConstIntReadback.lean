module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntParse
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the integer-constant module's native text reads back

* **The header.** `constHeaderPieces` and `constHeader_eq_*` are the zero-parameter header's lexer
  pieces and lines. With `OpTreeWaxLex.lex_pieces`, `lex_constHeaderText` is the header's lexer
  prefix property.
* **The body and the closing line.** `FlatLineLex.lex_renderInstrs_flat` and
  `OneFuncText.lex_close`, as `OneFuncLex` uses them.
* **Bracketing.** `brackets_elems` on `Proper` trees gives `sexpWatExec_constWatText` and
  `sexpWatFullExec_constWatText`.
* **Parse.** `textCore_constWatText` is that read with `ConstIntParse.parseSupported_c`.
* **Round trips.** `roundTrip_constI64` and `roundTrip_constI32` compose `decompile`, `render`,
  `ConstIntWat`'s production `compileWat` and `textCore`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex

/-- The zero-parameter header, as lexer pieces. -/
def constHeaderPieces (t : Silmaril.Wasm.IntType) : List Piece :=
  let T := Piece.word (typeWord t)
  [.lp, .word "type", .sp, .word "$t_0", .sp, .lp, .word "func", .sp, .lp, .word "result", .sp, T,
    .rp, .rp, .rp, .nl,
   .lp, .word "func", .sp, .word "$f_0", .sp, .lp, .word "export", .sp, .str "run", .rp, .sp, .lp,
    .word "type", .sp, .word "$t_0", .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

theorem constHeader_eq_i32 : constHeader .i32 =
    [⟨0, "(type $t_0 (func (result i32)))"⟩,
     ⟨0, "(func $f_0 (export \"run\") (type $t_0) (result i32)"⟩] := by decide

theorem constHeader_eq_i64 : constHeader .i64 =
    [⟨0, "(type $t_0 (func (result i64)))"⟩,
     ⟨0, "(func $f_0 (export \"run\") (type $t_0) (result i64)"⟩] := by decide

theorem constHeaderText_chars (t : Silmaril.Wasm.IntType) :
    (constHeaderText t).toList = charsOf (constHeaderPieces t) := by
  rw [constHeaderText, toList_join_map]
  cases t
  · rw [constHeader_eq_i32]; rfl
  · rw [constHeader_eq_i64]; rfl

/-- The header tokens. -/
def constHeaderToks (t : Silmaril.Wasm.IntType) : List Tok :=
  toks (constTypeTree t) ++ .lp :: elemToks (constFuncHead t)

theorem constHeader_toks (t : Silmaril.Wasm.IntType) :
    toksOf (constHeaderPieces t) = constHeaderToks t := by
  cases t <;> decide

theorem lex_constHeaderText (t : Silmaril.Wasm.IntType) (R : Chars) (ts : List Tok) (N : Nat)
    (hR : ∀ m ≥ N, lexGo .core3 m R = some ts) :
    ∀ m ≥ N + (constHeaderText t).length,
      lexGo .core3 m ((constHeaderText t).toList ++ R) = some (constHeaderToks t ++ ts) := by
  intro m hm
  have wh : WF (constHeaderPieces t) = true := by cases t <;> decide
  have := lex_pieces _ wh R ts N hR m
    (by rw [← constHeaderText_chars, String.length_toList]; exact hm)
  rw [constHeaderText_chars, this, constHeader_toks]

theorem proper_constTypeTree (t : Silmaril.Wasm.IntType) :
    OpTreeWaxLex.Proper (constTypeTree t) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact .atom _
    · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rintro x (rfl | rfl) <;> exact .atom _)

theorem proper_constFuncHead (t : Silmaril.Wasm.IntType) :
    ∀ x ∈ constFuncHead t, OpTreeWaxLex.Proper x := by
  simp only [constFuncHead, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  all_goals exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                            rintro x (rfl | rfl) <;> exact .atom _)

theorem doc_toks (t : Silmaril.Wasm.IntType) (xs : List SExp) :
    constHeaderToks t ++ (elemToks xs ++ [.rp]) =
      elemToks [constTypeTree t, listOf (constFuncHead t ++ xs)] := by
  simp [constHeaderToks, elemToks, toks_listOf, List.append_assoc]

theorem lit_tcode (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    (CTree.lit b).tcode = [Target.Instr.const (tconst t b)] := rfl

/-- **The production executable reader** on the module text. -/
theorem sexpWatExec_constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    sexpWatExec? .core3 (constWatText t b) = some (constWaxTree t b) := by
  have hf := flatAt_ctree 1 (by omega) (CTree.lit b)
  rw [lit_tcode] at hf
  have hs := renderInstrs_flat 1 straightWords _ hf
  have hs' : Wat.renderInstrs [Target.Instr.const (tconst t b)] 1 =
      .ok (flatBodyText [Target.Instr.const (tconst t b)]) := hs
  have hatoms :
      flatAtoms straightWords [Target.Instr.const (tconst t b)] = (CTree.lit b).srcToks := by
    have := flatAtoms_ctree (CTree.lit b); rwa [lit_tcode] at this
  unfold sexpWatExec? lexExec?
  have hb := lex_renderInstrs_flat 1 straightWords _ hf hs' [')', '\n'] [.rp] 3
    OneFuncText.lex_close
  have hlen : (constWatText t b).toList.length =
      (constHeaderText t).length + (flatBodyText [Target.Instr.const (tconst t b)]).length + 2 := by
    simp [constWatText, String.length_toList]; omega
  have hl := lex_constHeaderText t _ _ _ hb
  have hct : (constWatText t b).toList = (constHeaderText t).toList ++
      ((flatBodyText [Target.Instr.const (tconst t b)]).toList ++ [')', '\n']) := by
    simp [constWatText, String.toList_append, List.append_assoc]
  rw [hct, hl _ (by simp only [List.length_append, String.length_toList, List.length_cons,
      List.length_nil] at *; omega),
    doc_toks, hatoms]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [constTypeTree t, listOf (constFuncHead t ++ (CTree.lit b).srcToks)],
      OpTreeWaxLex.Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_constTypeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_constFuncHead t x hx
      · simp only [CTree.srcToks, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact .atom _
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [constTypeTree t, listOf (constFuncHead t ++ (CTree.lit b).srcToks)]).length + 1)
    (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

/-- The same, through the full production reader. -/
theorem sexpWatFullExec_constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    sexpWatFullExec? .core3 (constWatText t b) = some (constWaxTree t b) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_constWatText t b))

/-! ## Read-back and round trips -/

theorem textCore_constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    CoreWat.textCore (constWatText t b) = some (constModule (.num (.int t)) (.intConst t b)) := by
  rw [CoreWat.textCore, sexpWatFullExec_constWatText, Option.bind_some]
  exact ConstIntParse.parseSupported_c t b

theorem roundTrip_constI64 (b : BitVec 64) :
    ((Decompile.Convert.decompile (constI64 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI64 b) := by
  obtain ⟨s, hr, hc⟩ := compileWat_render_constI64 b
  rw [decompile_constI64, Except.toOption, Option.bind_some, hr, Except.toOption,
    Option.bind_some, hc, Except.toOption, Option.bind_some]
  exact textCore_constWatText .i64 b

theorem roundTrip_constI32 (b : BitVec 32) :
    ((Decompile.Convert.decompile (constI32 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI32 b) := by
  rw [decompile_constI32, Except.toOption, Option.bind_some, render_constAst, Except.toOption,
    Option.bind_some, compileWat_constText, Except.toOption, Option.bind_some, constI32_eq]
  exact textCore_constWatText .i32 b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback

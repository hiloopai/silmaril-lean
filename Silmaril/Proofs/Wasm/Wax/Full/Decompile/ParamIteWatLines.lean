module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLines
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: a result-valued `if` in Wax's native WAT printer -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLex

/-! ## Lines -/

theorem ifWords_val (t : Silmaril.Wasm.IntType) :
    Wat.blockHead "if" none (some (.valType (tval t))) =
      ["if", match t with | .i32 => "(result i32)" | .i64 => "(result i64)"] := by
  cases t <;> simp [Wat.blockHead, Wat.optId, Wat.blockType, Wat.paren, Wat.valType, tval]

theorem fill_ifHead (col : Nat) (t : Silmaril.Wasm.IntType) (hw : col + 15 ≤ Wat.margin) :
    Wat.fill col (Wat.blockHead "if" none (some (.valType (tval t)))) = [ifText t] := by
  have h2 : ("if" : String).length = 2 := rfl
  rw [ifWords_val]
  cases t
  · have h12 : ("(result i32)" : String).length = 12 := rfl
    simp only [Wat.fill, Wat.fill.go, h2, h12, Wat.margin] at hw ⊢
    simp (config := { decide := true }) [show col + 2 ≤ 78 by omega,
      show col + 2 + 1 + 12 ≤ 78 by omega, ifText]
  · have h12 : ("(result i64)" : String).length = 12 := rfl
    simp only [Wat.fill, Wat.fill.go, h2, h12, Wat.margin] at hw ⊢
    simp (config := { decide := true }) [show col + 2 ≤ 78 by omega,
      show col + 2 + 1 + 12 ≤ 78 by omega, ifText]

theorem instrLines_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) :
    Wat.instrLines d i = .ok ls := by
  cases h with
  | withElse t hw hth hel hne =>
    have hb : ¬ _ := hne
    rw [Wat.instrLines, instrsLines_nest hth, instrsLines_nest hel]
    simp only [Wat.fillLines, fill_ifHead (2 * d) t hw, bind, Except.bind, pure, Except.pure,
      List.isEmpty_iff, hb, ite_false]
    rfl
  | noElse t hw hth =>
    rw [Wat.instrLines, instrsLines_nest hth]
    simp [Wat.fillLines, fill_ifHead (2 * d) t hw, Wat.instrsLines, bind, Except.bind, pure,
      Except.pure]

theorem renderInstrs_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) :
    Wat.renderInstrs [i] d = .ok (String.join (ls.map fun l => l.render ++ "\n")) := by
  simp only [Wat.renderInstrs, Wat.instrsLines, instrLines_iteAt h, bind, Except.bind, pure,
    Except.pure, List.append_nil]

/-! ## Lexing and bracketing -/

/-- The pieces of an `if` head after its indentation. -/
def ifHeadPieces (t : Silmaril.Wasm.IntType) : List Piece :=
  [.word "if", .sp, .lp, .word "result", .sp, .word (typeWord t), .rp, .nl]

theorem ifHead_chars (t : Silmaril.Wasm.IntType) :
    (ifText t).toList ++ ['\n'] = charsOf (ifHeadPieces t) := by
  cases t <;> decide

theorem ifHead_toks (t : Silmaril.Wasm.IntType) :
    toksOf (ifHeadPieces t) =
      elemToks [.atom (.sym "if"), listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]] := by
  cases t <;> decide

theorem ifHead_wf (t : Silmaril.Wasm.IntType) : WF (ifHeadPieces t) = true := by
  cases t <;> decide

theorem linesPieces_ifHead (d : Nat) (t : Silmaril.Wasm.IntType) :
    LinesPieces [⟨d, ifText t⟩]
      [.atom (.sym "if"), listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]] := by
  refine ⟨List.replicate (2 * d) .sp ++ ifHeadPieces t, ?_, ?_, ?_, ?_⟩
  · have h1 := charsOf_replicate_sp (2 * d)
    have h2 := ifHead_chars t
    simp only [charsOf] at h1 h2
    simp [linesChars, Wat.Line.render, charsOf, String.toList_append, h1, ← h2]
  · exact wf_sps _ _ (by simp [ifHeadPieces]) (ifHead_wf t)
  · have h1 := toksOf_replicate_sp (2 * d)
    have h2 := ifHead_toks t
    simp only [toksOf] at h1 h2
    simp [toksOf, h1, h2]
  · exact .inr (by simp [ifHeadPieces, isWs])

theorem linesPieces_else (d : Nat) : LinesPieces [⟨d, "else"⟩] [.atom (.sym "else")] := by
  have h := linesPieces_flat d ["else"] (by simp) (by simp; decide)
  have e1 : flatText ["else"] = "else" := rfl
  have e2 : wordAtoms ["else"] = [.atom (.sym "else")] := by decide
  rwa [e1, e2] at h

theorem linesPieces_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) : LinesPieces ls ts := by
  cases h with
  | withElse t _ hth hel _ =>
    have := linesPieces_append (linesPieces_ifHead d t)
      (linesPieces_append (linesPieces_nestList hth)
        (linesPieces_append (linesPieces_else d)
          (linesPieces_append (linesPieces_nestList hel) (linesPieces_end d))))
    simpa using this
  | noElse t _ hth =>
    have := linesPieces_append (linesPieces_ifHead d t)
      (linesPieces_append (linesPieces_nestList hth) (linesPieces_end d))
    simpa using this

theorem lex_renderInstrs_iteAt {words : Target.TInstr → List String} {d : Nat}
    {i : Target.TInstr} {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts)
    {s : String} (hs : Wat.renderInstrs [i] d = .ok s) (R : Chars) (us : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some us) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks ts ++ us) := by
  rw [renderInstrs_iteAt h] at hs
  cases hs
  obtain ⟨ps, hc, hw, hk, _⟩ := linesPieces_iteAt h
  have hc' : (String.join (ls.map fun l => l.render ++ "\n")).toList = charsOf ps := by
    rw [toList_join_map (fun l : Wat.Line => l.render ++ "\n"), ← hc]; rfl
  intro m hm
  rw [hc', ← hk]
  refine lex_pieces ps hw R us M hR m ?_
  rw [← hc', String.length_toList]; exact hm

theorem proper_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) :
    ∀ x ∈ ts, OpTreeWaxLex.Proper x := by
  have hres : ∀ t : Silmaril.Wasm.IntType, OpTreeWaxLex.Proper
      (listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]) := by
    intro t
    refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> exact .atom _
  cases h with
  | withElse t _ hth hel _ =>
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl | hx | rfl
    · exact .atom _
    · exact hres t
    · exact proper_nestList hth x hx
    · exact .atom _
    · exact proper_nestList hel x hx
    · exact .atom _
  | noElse t _ hth =>
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl
    · exact .atom _
    · exact hres t
    · exact proper_nestList hth x hx
    · exact .atom _

theorem trees_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts)
    (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks ts).length, treesGo m (elemToks ts ++ R) = some (ts ++ zs, out) :=
  brackets_elems ts (fun x hx => brackets (proper_iteAt h x hx)) R zs out M hR

/-! ## The reader's branch premises -/

theorem nestList_noIdHead {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) : ∀ n, ts.head? ≠ some (.atom (.id n)) := by
  rcases NestWatLines.nestList_head h with e | ⟨s, tl, e⟩ <;> subst e <;> simp

theorem exprFuel_nestIfElse {words : Target.TInstr → List String} {d : Nat}
    {th el : List Target.TInstr} {lt le : List Wat.Line} {tt te : List SExp}
    (hth : NestList words (d + 1) th lt tt) (hel : NestList words (d + 1) el le te)
    (I : IdCtx) (t : Silmaril.Wasm.IntType) (ca cb : List Silmaril.Wasm.Instr)
    (rest : List SExp) (f : Nat) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } tt).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } te).map Subtype.val =
      some cb) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (tt ++ .atom (.sym "else") :: (te ++ [.atom (.sym "end")])) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .if_ (.value (.num (.int t))) ca cb :: r.1 :=
  exprFuel_ifElse I t ca cb rest f (balanced_nestList hth) (nestList_headAtom hth)
    (balanced_nestList hel) (nestList_noIdHead hel) hrest hca hcb

theorem exprFuel_nestIfNoElse {words : Target.TInstr → List String} {d : Nat}
    {th : List Target.TInstr} {lt : List Wat.Line} {tt : List SExp}
    (hth : NestList words (d + 1) th lt tt)
    (I : IdCtx) (t : Silmaril.Wasm.IntType) (ca : List Silmaril.Wasm.Instr)
    (rest : List SExp) (f : Nat) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } tt).map Subtype.val =
      some ca) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (tt ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .if_ (.value (.num (.int t))) ca [] :: r.1 :=
  exprFuel_ifNoElse I t ca rest f (balanced_nestList hth) (nestList_headAtom hth) hrest hca

/-! ## The representative -/

theorem iteAt_rep : ∃ ls ts, IteAt straightWords 1 iteRepIf ls ts := by
  have hth := NestList.cons (NestAt.block (words := straightWords) (d := 2) .i32 (by decide)
    (nestList_optree 3 (by omega) .i32 (.param 1))) .nil
  have hel := nestList_optree 2 (by omega) .i32 (.param 0)
  exact ⟨_, _, .withElse .i32 (by decide) hth hel (by simp [OpTree.tcode])⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines

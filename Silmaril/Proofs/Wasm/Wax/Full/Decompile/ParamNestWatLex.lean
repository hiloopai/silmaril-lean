module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFlatLineLex
import all Init.Data.String.Defs

@[expose] public section

/-! # Proofs: the production lexer and bracketer on a printed nested body

A nested body's lines are of three shapes: a flat line of plain words, a block head
`block (result T)`, and `end` (a flat line of one word). Each is a well-formed piece list
(`OpTreeWaxLex.WF`) ending in a newline, so the whole text is one (`LinesPieces`), and
`lex_pieces` reads it. Its tokens are `elemToks ts`; every token tree is proper, so
`brackets_elems` brackets them back to `ts`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex

/-- The characters of lines, each ended by a newline. -/
def linesChars (ls : List Wat.Line) : Chars := ls.flatMap fun l => (l.render ++ "\n").toList

/-- Lines that are a well-formed piece list with tokens `elemToks ts`, ending in whitespace. -/
def LinesPieces (ls : List Wat.Line) (ts : List SExp) : Prop :=
  ∃ ps : List Piece, linesChars ls = charsOf ps ∧ WF ps = true ∧ toksOf ps = elemToks ts ∧
    (ps = [] ∨ ps.getLast?.map isWs = some true)

theorem linesPieces_nil : LinesPieces [] [] := ⟨[], rfl, rfl, rfl, .inl rfl⟩

theorem linesPieces_append {l₁ l₂ : List Wat.Line} {t₁ t₂ : List SExp}
    (h₁ : LinesPieces l₁ t₁) (h₂ : LinesPieces l₂ t₂) : LinesPieces (l₁ ++ l₂) (t₁ ++ t₂) := by
  obtain ⟨p₁, c₁, w₁, k₁, e₁⟩ := h₁
  obtain ⟨p₂, c₂, w₂, k₂, e₂⟩ := h₂
  refine ⟨p₁ ++ p₂, ?_, ?_, ?_, ?_⟩
  · simp [linesChars, charsOf] at c₁ c₂ ⊢; rw [c₁, c₂]
  · rcases e₁ with rfl | l₁
    · simpa using w₂
    · rcases e₂ with rfl | _
      · simpa using w₁
      · by_cases hp₁ : p₁ = []
        · subst hp₁; simpa using w₂
        · by_cases hp₂ : p₂ = []
          · subst hp₂; simpa using w₁
          · exact WF_append p₁ p₂ w₁ w₂ hp₁ l₁ hp₂
  · simp [toksOf, elemToks_append] at k₁ k₂ ⊢; rw [k₁, k₂]
  · by_cases hp₂ : p₂ = []
    · subst hp₂; simpa using e₁
    · rcases e₂ with h | l₂
      · exact absurd h hp₂
      · exact .inr (by rw [List.getLast?_append_of_ne_nil _ hp₂]; exact l₂)

theorem elemToks_wordAtoms : ∀ ws : List String,
    elemToks (wordAtoms ws) = ws.map fun w => Tok.atom (classify w.toList)
  | [] => rfl
  | w :: ws => by
    have ih := elemToks_wordAtoms ws
    simp [elemToks, wordAtoms, Render.toks] at ih ⊢
    exact ih

/-- A flat line of plain words. -/
theorem linesPieces_flat (d : Nat) (ws : List String) (hne : ws ≠ [])
    (hw : ∀ w ∈ ws, PlainWord w) : LinesPieces [⟨d, flatText ws⟩] (wordAtoms ws) :=
  ⟨linePieces d ws, by rw [← line_chars]; simp [linesChars], line_wf d ws hne hw,
    by rw [line_toks, elemToks_wordAtoms], .inr (line_last d ws)⟩

/-- The pieces of a block head after its indentation. -/
def headPieces (t : Silmaril.Wasm.IntType) : List Piece :=
  [.word "block", .sp, .lp, .word "result", .sp, .word (typeWord t), .rp, .nl]

theorem head_chars (t : Silmaril.Wasm.IntType) :
    (blockText t).toList ++ ['\n'] = charsOf (headPieces t) := by
  cases t <;> decide

theorem head_toks (t : Silmaril.Wasm.IntType) :
    toksOf (headPieces t) =
      elemToks [.atom (.sym "block"),
        listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]] := by
  cases t <;> decide

theorem head_wf (t : Silmaril.Wasm.IntType) : WF (headPieces t) = true := by
  cases t <;> decide

/-- A block head line. -/
theorem linesPieces_head (d : Nat) (t : Silmaril.Wasm.IntType) :
    LinesPieces [⟨d, blockText t⟩]
      [.atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]] := by
  refine ⟨List.replicate (2 * d) .sp ++ headPieces t, ?_, ?_, ?_, ?_⟩
  · have h1 := charsOf_replicate_sp (2 * d)
    have h2 := head_chars t
    simp only [charsOf] at h1 h2
    simp [linesChars, Wat.Line.render, charsOf, String.toList_append, h1, ← h2]
  · exact wf_sps _ _ (by simp [headPieces]) (head_wf t)
  · have h1 := toksOf_replicate_sp (2 * d)
    have h2 := head_toks t
    simp only [toksOf] at h1 h2
    simp [toksOf, h1, h2]
  · exact .inr (by simp [headPieces, isWs])

/-- An `end` line. -/
theorem linesPieces_end (d : Nat) : LinesPieces [⟨d, "end"⟩] [.atom (.sym "end")] := by
  have h := linesPieces_flat d ["end"] (by simp) (by simp; decide)
  have e1 : flatText ["end"] = "end" := rfl
  have e2 : wordAtoms ["end"] = [.atom (.sym "end")] := by decide
  rwa [e1, e2] at h

mutual

theorem linesPieces_nestAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} : NestAt words d i ls ts → LinesPieces ls ts
  | .flat h _ _ => linesPieces_flat d _ h.ne h.words
  | .block t _ hb => by
    have := linesPieces_append (linesPieces_head d t)
      (linesPieces_append (linesPieces_nestList hb) (linesPieces_end d))
    simpa using this

theorem linesPieces_nestList {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp} :
    NestList words d is ls ts → LinesPieces ls ts
  | .nil => linesPieces_nil
  | .cons hi his => linesPieces_append (linesPieces_nestAt hi) (linesPieces_nestList his)

end

theorem proper_wordAtoms (ws : List String) : ∀ x ∈ wordAtoms ws, OpTreeWaxLex.Proper x := by
  intro x hx
  simp only [wordAtoms, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact .atom _

mutual

theorem proper_nestAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} : NestAt words d i ls ts → ∀ x ∈ ts, OpTreeWaxLex.Proper x
  | .flat _ _ _ => proper_wordAtoms _
  | .block t _ hb => by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | hx | rfl
    · exact .atom _
    · refine .list ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> exact .atom _
    · exact proper_nestList hb x hx
    · exact .atom _

theorem proper_nestList {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp} :
    NestList words d is ls ts → ∀ x ∈ ts, OpTreeWaxLex.Proper x
  | .nil => by simp
  | .cons hi his => by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact proper_nestAt hi x hx
    · exact proper_nestList his x hx

end

/-! ## The rendered body -/

theorem lex_renderInstrs_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) {s : String} (hs : Wat.renderInstrs is d = .ok s)
    (R : Chars) (us : List Tok) (M : Nat) (hR : ∀ m ≥ M, lexGo .core3 m R = some us) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks ts ++ us) := by
  rw [renderInstrs_nest h] at hs
  cases hs
  obtain ⟨ps, hc, hw, hk, _⟩ := linesPieces_nestList h
  have hc' : (String.join (ls.map fun l => l.render ++ "\n")).toList = charsOf ps := by
    rw [toList_join_map (fun l : Wat.Line => l.render ++ "\n"), ← hc]; rfl
  intro m hm
  rw [hc', ← hk]
  refine lex_pieces ps hw R us M hR m ?_
  rw [← hc', String.length_toList]; exact hm

theorem trees_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks ts).length, treesGo m (elemToks ts ++ R) = some (ts ++ zs, out) :=
  brackets_elems ts (fun x hx => brackets (proper_nestList h x hx)) R zs out M hR

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLex

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockSource

@[expose] public section

/-! # Proofs: render and lex the shared `if` model's source -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_space)

/-! ## Render -/

theorem stmts_single (e : BTree) (n : Nat) :
    Render.stmts n [e.wax .i32] =
      .ok (String.ofList (bIndent n ++ e.stmtText .i32 n ++ [';', '\n'])) := by
  simp only [Render.stmts, render_b .i32 e n Render.pStmt, startsWithBlock_wax .i32 e,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  rw [← String.toList_inj]
  unfold BTree.stmtText
  split <;> simp_all [Render.indent, Render.pStmt, toString, bIndent]

theorem render_iExpr (c a b : BTree) :
    Render.expr 1 Render.pStmt (iWax c a b) = .ok (String.ofList (iStmtText c a b)) := by
  have hcs := render_b .i32 c 1 Render.pAssign
  have has := stmts_single a 2
  have hbs := stmts_single b 2
  simp only [iWax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, Render.expr,
    Render.desc, Render.blockType, Convert.numType, Render.valType, hcs, has, hbs, bind,
    Except.bind, pure, Except.pure, Render.desc.label]
  simp only [Render.braced, Except.ok.injEq]
  rw [← String.toList_inj]
  simp [iStmtText, Render.indent, bIndent, tyName, Render.pAssign, toString]

theorem render_iStmt (c a b : BTree) :
    Render.stmts 1 [iWax c a b] =
      .ok ("    " ++ String.ofList (iStmtText c a b ++ [';', '\n'])) := by
  have hst : Render.startsWithBlock (iWax c a b) = false := by
    simp [iWax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.startsWithBlock]
  simp only [Render.stmts, render_iExpr c a b, hst, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq]
  rw [← String.toList_inj]
  simp [Render.indent]

theorem render_iModule (c a b : BTree) :
    Render.render (iAst c a b) = .ok (iModText c a b) := by
  rw [ast_i, Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.render_boundModule
    .i32 _ _ (render_iStmt c a b)]
  apply congrArg Except.ok
  rw [iModText]
  apply congrArg String.ofList
  simp

/-! ## Lex: three segments of the statement -/

section Segs

variable {src : LexSource} {pre post : List Char}

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unreachableTactic false in
/-- A branch after its `{`: newline, indentation, the statement, `;`, newline, indentation, `}`. -/
theorem seg_branch (x : BTree) {c : Char} (hc : ExprFollow c)
    (h : src.chars.toList = pre ++ ('\n' :: (bIndent 2 ++ x.stmtText .i32 2 ++ ';' :: '\n' ::
      (bIndent 1 ++ ['}']))) ++ c :: post) :
    ∃ n, RunSeg src pre.length
      (pre.length + (1 + 8 + (x.stmtText .i32 2).length + 2 + 4 + 1)) n
      (x.stmtKinds .i32 ++ [.semi, .rbrace]) := by
  have hI : ∀ m, bIndent m = List.replicate (4 * m) ' ' := fun _ => rfl
  obtain ⟨d, r, hd, hh⟩ := stmtText_head .i32 2 x
  have s1 := seg_nl (src := src) (pre := pre)
    (post := bIndent 2 ++ x.stmtText .i32 2 ++ ';' :: '\n' :: (bIndent 1 ++ '}' :: c :: post))
    (by rw [h]; simp)
  have s2 := seg_ws (src := src) (pre := pre ++ ['\n']) (d := d)
    (post := r ++ ';' :: '\n' :: (bIndent 1 ++ '}' :: c :: post)) 8 (by omega)
    (by rw [h, hd]; simp [hI]) (bhead_ne hh).1 (bhead_ne hh).2
  obtain ⟨n3, s3⟩ := seg_stmt .i32 x 2 (by omega) (src := src)
    (pre := pre ++ ['\n'] ++ bIndent 2) (post := '\n' :: (bIndent 1 ++ '}' :: c :: post))
    (by rw [h]; simp)
  have s4 := seg_fixed (src := src) (pre := pre ++ ['\n'] ++ bIndent 2 ++ x.stmtText .i32 2)
    (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (post := bIndent 1 ++ '}' :: c :: post) (by decide) (by decide) (by rw [h]; simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := seg_nl (src := src) (pre := pre ++ ['\n'] ++ bIndent 2 ++ x.stmtText .i32 2 ++ [';'])
    (post := bIndent 1 ++ '}' :: c :: post) (by rw [h]; simp)
  have s6 := seg_ws (src := src)
    (pre := pre ++ ['\n'] ++ bIndent 2 ++ x.stmtText .i32 2 ++ [';', '\n']) (d := '}')
    (post := c :: post) 4 (by omega) (by rw [h]; simp [hI]) (by decide) (by decide)
  have s7 := seg_rbrace (src := src)
    (pre := pre ++ ['\n'] ++ bIndent 2 ++ x.stmtText .i32 2 ++ [';', '\n'] ++ bIndent 1)
    (post := post) (c := c) (by rw [h]; simp) hc
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 ?_)
    s3 ?_) s4 ?_) s5 ?_) s6 ?_) s7 ?_).congr rfl ?_ rfl ?_⟩
  all_goals (simp [hI, tyName, String.length_toList] <;> omega)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unreachableTactic false in
/-- The head `if C => i32 {`. -/
theorem seg_head (x : BTree)
    (h : src.chars.toList = pre ++ ("if ".toList ++ x.text .i32 1 2 ++ " => ".toList ++
      (tyName .i32).toList ++ [' ', '{']) ++ '\n' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (3 + (x.text .i32 1 2).length + 4 + 3 + 2)) n
      ([.if_] ++ x.kinds .i32 2 ++ [.fatarrow, .ident (tyName .i32), .lbrace]) := by
  have hI : ∀ m, bIndent m = List.replicate (4 * m) ' ' := fun _ => rfl
  have h3 : ("i32" : String).length = 3 := rfl
  obtain ⟨d, r, hd, hh⟩ := text_head .i32 1 x 2
  have h' : src.chars.toList = pre ++ ['i', 'f'] ++ ' ' :: (x.text .i32 1 2 ++ ' ' :: '=' :: '>' ::
      ' ' :: 'i' :: '3' :: '2' :: ' ' :: '{' :: '\n' :: post) := by
    rw [h]; simp [tyName]
  have s1 := seg_fixed (src := src) (pre := pre) (s := "if") (t := .if_) (c0 := 'i')
    (rest := ['f']) (c := ' ') (post := x.text .i32 1 2 ++ ' ' :: '=' :: '>' :: ' ' :: 'i' ::
      '3' :: '2' :: ' ' :: '{' :: '\n' :: post) (by decide) (by decide) (by rw [h'])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := seg_space (src := src) (pre := pre ++ ['i', 'f']) (d := d)
    (post := r ++ ' ' :: '=' :: '>' :: ' ' :: 'i' :: '3' :: '2' :: ' ' :: '{' :: '\n' :: post)
    (by rw [h', hd]; simp) (bhead_ne hh).1 (bhead_ne hh).2
  obtain ⟨n3, s3⟩ := seg_b .i32 x 1 2 (le_refl _) (src := src) (pre := pre ++ ['i', 'f', ' '])
    (post := '=' :: '>' :: ' ' :: 'i' :: '3' :: '2' :: ' ' :: '{' :: '\n' :: post) (c := ' ')
    (by rw [h']; simp) (.inl rfl)
  have s4 := seg_space (src := src) (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2) (d := '=')
    (post := '>' :: ' ' :: 'i' :: '3' :: '2' :: ' ' :: '{' :: '\n' :: post) (by rw [h']; simp)
    (by decide) (by decide)
  have s5 := seg_fixed (src := src) (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2 ++ [' '])
    (s := "=>") (t := .fatarrow) (c0 := '=') (rest := ['>']) (c := ' ')
    (post := 'i' :: '3' :: '2' :: ' ' :: '{' :: '\n' :: post) (by decide) (by decide)
    (by rw [h']; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s6 := seg_space (src := src)
    (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2 ++ [' ', '=', '>']) (d := 'i')
    (post := '3' :: '2' :: ' ' :: '{' :: '\n' :: post) (by rw [h']; simp) (by decide) (by decide)
  have s7 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.seg_tyName (src := src)
    (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2 ++ [' ', '=', '>', ' ']) (tyName .i32)
    (tyName_ok .i32) (c := ' ') (post := '{' :: '\n' :: post) (.inr rfl)
    (by rw [h']; simp [tyName])
  have s8 := seg_space (src := src)
    (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2 ++ [' ', '=', '>', ' '] ++
      (tyName .i32).toList) (d := '{') (post := '\n' :: post) (by rw [h']; simp [tyName])
    (by decide) (by decide)
  have s9 := seg_fixed (src := src)
    (pre := pre ++ ['i', 'f', ' '] ++ x.text .i32 1 2 ++ [' ', '=', '>', ' '] ++
      (tyName .i32).toList ++ [' ']) (s := "{") (t := .lbrace) (c0 := '{') (rest := [])
    (c := '\n') (post := post) (by decide) (by decide) (by rw [h']; simp [tyName])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq s1 s2 ?_) s3 ?_) s4 ?_) s5 ?_) s6 ?_) s7 ?_) s8 ?_) s9 ?_).congr rfl ?_ rfl ?_⟩
  all_goals (simp [hI, tyName, String.length_toList, h3] <;> omega)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unreachableTactic false in
/-- The middle ` else {`. -/
theorem seg_else (h : src.chars.toList = pre ++ [' ', 'e', 'l', 's', 'e', ' ', '{'] ++
    '\n' :: post) : RunSeg src pre.length (pre.length + 7) 4 [.else_, .lbrace] := by
  have hI : ∀ m, bIndent m = List.replicate (4 * m) ' ' := fun _ => rfl
  have s1 := seg_space (src := src) (pre := pre) (d := 'e')
    (post := 'l' :: 's' :: 'e' :: ' ' :: '{' :: '\n' :: post) (by rw [h]; simp) (by decide)
    (by decide)
  have s2 := seg_fixed (src := src) (pre := pre ++ [' ']) (s := "else") (t := .else_)
    (c0 := 'e') (rest := ['l', 's', 'e']) (c := ' ') (post := '{' :: '\n' :: post)
    (by decide) (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have s3 := seg_space (src := src) (pre := pre ++ [' ', 'e', 'l', 's', 'e']) (d := '{')
    (post := '\n' :: post) (by rw [h]; simp) (by decide) (by decide)
  have s4 := seg_fixed (src := src) (pre := pre ++ [' ', 'e', 'l', 's', 'e', ' ']) (s := "{")
    (t := .lbrace) (c0 := '{') (rest := []) (c := '\n') (post := post) (by decide)
    (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 ?_) s3 ?_) s4 ?_).congr rfl ?_ rfl ?_
  all_goals (simp [hI, tyName, String.length_toList] <;> omega)

end Segs

/-! ## Lex: the statement and the module -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP (text_all stmtText_ascii) in
theorem iStmt_ascii (c a b : BTree) : ∀ ch ∈ iStmtText c a b, ch.toNat < 128 := by
  have h1 := text_all .i32 c 1 2
  have h2 : (a.stmtText .i32 2).all (fun ch => decide (ch.toNat < 128)) = true :=
    List.all_eq_true.mpr fun ch h => decide_eq_true (stmtText_ascii .i32 a 2 ch h)
  have h3 : (b.stmtText .i32 2).all (fun ch => decide (ch.toNat < 128)) = true :=
    List.all_eq_true.mpr fun ch h => decide_eq_true (stmtText_ascii .i32 b 2 ch h)
  have hall : (iStmtText c a b).all (fun ch => decide (ch.toNat < 128)) = true := by
    simp [iStmtText, List.all_append, h1, h2, h3, bIndent, tyName]
  intro ch hch
  simpa using List.all_eq_true.mp hall ch hch

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem stmtLex_i (c a b : BTree) :
    StmtLex ⟨iStmtText c a b, iStmtKinds c a b⟩ := by
  have hI : ∀ m, bIndent m = List.replicate (4 * m) ' ' := fun _ => rfl
  have h3 : ("i32" : String).length = 3 := rfl
  refine ⟨⟨'i', (iStmtText c a b).tail, by simp [iStmtText], by decide, by decide⟩,
    iStmt_ascii c a b, ?_⟩
  intro src pre post h
  have h' : src.chars.toList = pre ++ ("if ".toList ++ c.text .i32 1 2 ++ " => ".toList ++
      (tyName .i32).toList ++ [' ', '{']) ++ ('\n' :: (bIndent 2 ++ a.stmtText .i32 2 ++
      ';' :: '\n' :: (bIndent 1 ++ ['}']))) ++ [' ', 'e', 'l', 's', 'e', ' ', '{'] ++
      ('\n' :: (bIndent 2 ++ b.stmtText .i32 2 ++ ';' :: '\n' :: (bIndent 1 ++ ['}']))) ++
      ';' :: post := by
    rw [h]; simp [iStmtText]
  obtain ⟨n1, s1⟩ := seg_head c (src := src) (pre := pre)
    (post := bIndent 2 ++ a.stmtText .i32 2 ++ ';' :: '\n' :: (bIndent 1 ++ '}' :: ' ' :: 'e' ::
      'l' :: 's' :: 'e' :: ' ' :: '{' :: '\n' :: (bIndent 2 ++ b.stmtText .i32 2 ++ ';' :: '\n' ::
        (bIndent 1 ++ '}' :: ';' :: post)))) (by rw [h']; simp)
  obtain ⟨n2, s2⟩ := seg_branch a (c := ' ') (.inl rfl) (src := src)
    (pre := pre ++ ("if ".toList ++ c.text .i32 1 2 ++ " => ".toList ++ (tyName .i32).toList ++
      [' ', '{']))
    (post := 'e' :: 'l' :: 's' :: 'e' :: ' ' :: '{' :: '\n' :: (bIndent 2 ++ b.stmtText .i32 2 ++
      ';' :: '\n' :: (bIndent 1 ++ '}' :: ';' :: post))) (by rw [h']; simp)
  have s3 := seg_else (src := src)
    (pre := pre ++ ("if ".toList ++ c.text .i32 1 2 ++ " => ".toList ++ (tyName .i32).toList ++
      [' ', '{']) ++ ('\n' :: (bIndent 2 ++ a.stmtText .i32 2 ++ ';' :: '\n' ::
        (bIndent 1 ++ ['}']))))
    (post := bIndent 2 ++ b.stmtText .i32 2 ++ ';' :: '\n' :: (bIndent 1 ++ '}' :: ';' :: post))
    (by rw [h']; simp)
  obtain ⟨n4, s4⟩ := seg_branch b (c := ';') (.inr (.inr (.inr rfl))) (src := src)
    (pre := pre ++ ("if ".toList ++ c.text .i32 1 2 ++ " => ".toList ++ (tyName .i32).toList ++
      [' ', '{']) ++ ('\n' :: (bIndent 2 ++ a.stmtText .i32 2 ++ ';' :: '\n' ::
        (bIndent 1 ++ ['}']))) ++ [' ', 'e', 'l', 's', 'e', ' ', '{'])
    (post := post) (by rw [h'])
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 ?_) s3 ?_) s4 ?_).congr rfl ?_ rfl ?_⟩
  all_goals (simp [iStmtText, iStmtKinds, hI, tyName, h3, String.length_toList] <;> omega)

/-- **Lexing the rendered module**: the production lexer reads it as the boundary kinds. -/
theorem lex_iModule (c a b : BTree) :
    ∃ ts, lex (iModText c a b).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi]) := by
  obtain ⟨ts, hl, hk⟩ := lex_boundStmtModule .i32
    ⟨iStmtText c a b, iStmtKinds c a b⟩ [] (stmtLex_i c a b) (by simp)
  exact ⟨ts, by simpa [stmtsLit, iModText] using hl, by simpa [stmtsKinds] using hk⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex

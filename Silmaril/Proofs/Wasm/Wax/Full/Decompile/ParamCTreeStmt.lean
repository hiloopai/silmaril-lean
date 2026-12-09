module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParseBack.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeExprParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeModuleRender
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtListParse
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule

@[expose] public section

/-! # Proofs: constant trees as function-body statements -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeStmt

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse
  (csize_le_kinds kinds_low kinds_head ident_next binTok_stmt)

variable {t : Silmaril.Wasm.IntType}

theorem stmts_ct (c : CTree t) :
    Render.stmts 1 [(ctStmt t c).wax] =
      .ok ("    " ++ String.ofList (ctStmt t c).text ++ ";\n") := by
  simp only [ctStmt, Render.stmts, render_ctree 1 c Render.pStmt,
    Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.startsWithBlock_cwax c, bind,
    Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply String.ext
  simp [Render.indent, Render.pStmt, String.toList_append]

theorem stmtLex_ct (c : CTree t) : StmtLex (ctStmt t c).lex := by
  obtain ⟨d, r, hd, hh⟩ := Proofs.Wasm.Wax.Full.LexInt.CTree.text_head c 1
  have hne := Proofs.Wasm.Wax.Full.LexInt.CTree.head_ne hh
  refine ⟨⟨d, r, by simp [ctStmt, FnBodyRoundTrip.BodyStmt.lex, hd], hne.1, hne.2.1⟩, ?_, ?_⟩
  · exact Proofs.Wasm.Wax.Full.LexInt.CTreeModule.text_ascii c 1
  · intro src pre post h
    obtain ⟨m, hm⟩ := seg_ctree c 1 (src := src) (pre := pre) (post := post) (ch := ';') h
      ⟨.inr (.inr (.inr rfl)), by simp⟩
    exact ⟨m, hm.congr rfl rfl rfl (kinds_low 1 (by omega) c)⟩

theorem stmtCursor_ct (c : CTree t) : FnBodyRoundTrip.StmtCursor (ctStmt t c) := by
  intro ts n j k r es bs hn h htail
  simp only [ctStmt] at hn h htail ⊢
  obtain ⟨x, kk, hx, hw, hk⟩ := CTreeExprParse.expr_ctreeKinds (recvOK t) c
    (n - 2 - 16 * c.csize - 16) 0 .semi r j (by omega) h (Or.inl (by simp))
  rw [show n - 2 - 16 * c.csize - 16 + 16 * c.csize + 16 = n - 2 by omega] at hx
  have hq : (KL ts).drop (j + (ctreeKinds 0 c).length) = .semi :: r := fdrop_add h
  obtain ⟨u, rr, hkd, hu⟩ := kinds_head 0 c
  have hpos : j < j + (ctreeKinds 0 c).length := by rw [hkd]; simp
  have hd : (KL ts).drop j = u :: (rr ++ .semi :: r) := by rw [h, hkd]; rfl
  have lit : StmtListParse.LitHead u → ∃ y b,
      StmtBlockParse.BlkSeq ts n j (y :: es) (b :: bs) k ∧ relocInstr Loc.dummy y = c.wax := by
    intro ht
    have hst := StmtListParse.statement_lit hd ht hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt hd
      (Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_lit ht) hpos hst hq htail, hw⟩
  rcases hu with rfl | rfl | ⟨_, rfl⟩ | ⟨x0, rfl⟩
  · exact lit (Or.inr (Or.inl rfl))
  · exact lit (Or.inl rfl)
  · exact lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
  · obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, rr ++ .semi :: r = t1 :: r1 := by
      cases rr with
      | nil => exact ⟨_, _, rfl⟩
      | cons y ys => exact ⟨_, _, rfl⟩
    have hu : t1 ≠ .equal ∧ compoundOp? t1 = none := by
      rcases ident_next 0 c _ rr hkd with rfl | ⟨o, ho⟩
      · simp at h1; rw [← h1.1]; exact ⟨by simp, rfl⟩
      · cases rr with
        | nil => simp at ho
        | cons y ys => simp at ho h1; rw [← h1.1, ho]; exact binTok_stmt o
    rw [h1] at hd
    have hst := StmtListParse.statement_ident hd hu.1 hu.2 hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt hd (StmtListParse.stmtHead_ident _) hpos hst
      (by rw [hq]) htail, hw⟩

/-- **Every constant tree** satisfies the statement contract. -/
theorem stmtRT_ct (c : CTree t) : FnBodyRoundTrip.StmtRT (ctStmt t c) := by
  refine ⟨stmts_ct c, stmtLex_ct c, ?_, stmtCursor_ct c⟩
  have := csize_le_kinds 0 c
  simp only [ctStmt]
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeStmt

module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBStmtText
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the block subprofile's source prefix

The module's body is one statement, `e.stmtText t 1`. Render, lex and parse compose the tree
facts (`ParamEBlock`, `ParamEBlockLex`, `ParamEBlockParse`) with the shared two-parameter shell:
`render_boundModule`, `lex_boundStmtModule` and `parseTokens_boundBody`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse

/-! ## Render -/

theorem render_bModule (t : IntType) (e : BTree) :
    Render.render (boundModuleAst t [e.wax t]) =
      .ok (String.ofList ((modPrefix t).toList ++ e.stmtText t 1 ++ ";\n}\n".toList)) := by
  have hs : Render.stmts 1 [e.wax t] =
      .ok ("    " ++ String.ofList (e.stmtText t 1 ++ [';', '\n'])) := by
    simp only [Render.stmts, render_b t e 1 Render.pStmt, startsWithBlock_wax t e, bind,
      Except.bind, pure, Except.pure, Except.ok.injEq]
    rw [← String.toList_inj]
    unfold BTree.stmtText
    split <;> simp_all [Render.indent, Render.pStmt, toString]
  rw [Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CallModuleParse.render_boundModule t _ _ hs]
  congr 1
  rw [← String.toList_inj]
  simp

/-! ## Lex -/

theorem text_all (t : IntType) : ∀ (e : BTree) (n p : Nat),
    (e.text t n p).all (fun c => decide (c.toNat < 128)) = true
  | .local k, _, _ => by
    have := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k.val)
    simp only [BTree.text, List.all_eq_true, decide_eq_true_eq]
    simpa [GenCall.text] using this
  | .bin o a b, n, p => by
    have hs : (binSpell o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases o <;> (try (rename_i s; cases s)) <;> decide
    have hrot : (rotName o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      obtain ⟨x, hx, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.rotName_toList (o := o)
      rw [hx]; rcases hxv with rfl | rfl <;> decide
    simp only [BTree.text]
    split <;> split <;> simp [List.all_append, List.all_cons, text_all t a, text_all t b, hs, hrot]
  | .blk e, n, p => by
    have hty : (tyName t).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases t <;> decide
    simp only [BTree.text, bIndent]
    split <;> simp [List.all_append, List.all_cons, text_all t e, hty, List.all_replicate]

theorem stmtText_ascii (t : IntType) (e : BTree) (n : Nat) :
    ∀ c ∈ e.stmtText t n, c.toNat < 128 := by
  intro c hc
  have h := text_all t e n 1
  unfold BTree.stmtText at hc
  split at hc
  · simp at hc
    rcases hc with rfl | hc | rfl
    · decide
    · simpa using List.all_eq_true.mp h c hc
    · decide
  · simpa using List.all_eq_true.mp h c hc

/-- The body statement as a `StmtRun` statement. -/
def blex (t : IntType) (e : BTree) : LexStmt := ⟨e.stmtText t 1, e.stmtKinds t⟩

theorem stmtLex_b (t : IntType) (e : BTree) : StmtLex (blex t e) := by
  obtain ⟨d, r, hd, hh⟩ := stmtText_head t 1 e
  exact ⟨⟨d, r, hd, (bhead_ne hh).1, (bhead_ne hh).2⟩, stmtText_ascii t e 1,
    fun _ _ _ h => seg_stmt t e 1 (le_refl _) h⟩

theorem lex_bModule (t : IntType) (e : BTree) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ e.stmtText t 1 ++ ";\n}\n".toList)).toUTF8 =
        .ok ts ∧ ts.toList.map (·.tok) = boundModKinds t (e.stmtKinds t ++ [.semi]) := by
  obtain ⟨ts, hl, hk⟩ := lex_boundStmtModule t (blex t e) [] (stmtLex_b t e) (by simp)
  exact ⟨ts, by simpa [stmtsLit, blex] using hl, by simpa [stmtsKinds, blex] using hk⟩

/-! ## Parse -/

theorem size_le_kinds (t : IntType) : ∀ (p : Nat) (e : BTree), e.size ≤ (e.kinds t p).length
  | _, .local _ => by simp [BTree.size, BTree.kinds]
  | p, .bin o a b => by
    have ha := size_le_kinds t 13 a
    have ha' := size_le_kinds t (binLvl o) a
    have hb := size_le_kinds t 2 b
    have hb' := size_le_kinds t (binLvl o + 1) b
    simp only [BTree.kinds, BTree.size]
    split <;> split <;> simp <;> omega
  | _, .blk e => by
    have he := size_le_kinds t 0 e
    simp only [BTree.kinds, BTree.size]
    split <;> simp <;> omega

theorem size_le_stmtKinds (t : IntType) (e : BTree) : e.size ≤ (e.stmtKinds t).length := by
  have := size_le_kinds t 0 e
  unfold BTree.stmtKinds
  split <;> simp <;> omega

theorem parseTokens_b {ts : Array LToken} (t : IntType) (e : BTree)
    (h : ts.toList.map (·.tok) = boundModKinds t (e.stmtKinds t ++ [.semi])) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst t [e.wax t] := by
  have hb := size_le_stmtKinds t e
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  refine BoundBlkParse.parseTokens_boundBlk (d := 64 * e.size + 20) (fun n hn => ?_) (by omega) h
  have h34 : (KL ts).drop 34 = e.stmtKinds t ++ .semi :: [.rbrace, .eof] := by
    have h' : KL ts = boundPrefixKinds t ++ ((e.stmtKinds t ++ [.semi]) ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  by_cases hb' : e.isBlk = true
  · -- a bare block body: a `stmtList` block item followed by `;`
    obtain ⟨c, rfl⟩ : ∃ c, e = .blk c := by
      cases e with
      | blk c => exact ⟨c, rfl⟩
      | _ => simp [BTree.isBlk] at hb'
    have hsk : (BTree.blk c).stmtKinds t = (BTree.blk c).kinds t 0 := rfl
    rw [hsk] at h34
    obtain ⟨x, hx, hxw⟩ := (frun_b t (ts := ts) c.size).2 c (le_refl _)
      (n - 64 * c.size - 16) 34 _ h34
    have hdo : (KL ts).drop 34 = .do_ :: (([Token.ident (tyName t), .lbrace] ++
        c.stmtKinds t ++ [.semi, .rbrace]) ++ .semi :: [.rbrace, .eof]) := by
      rw [h34]; simp [BTree.kinds, BTree.stmtKinds]
    have hq : (KL ts).drop (34 + ((BTree.blk c).kinds t 0).length) = .semi :: [.rbrace, .eof] :=
      fdrop_add h34
    have hcs : c.size + 1 = (BTree.blk c).size := rfl
    refine ⟨[x], [true], ?_, by simp [hxw]⟩
    rw [hsk, show 34 + ((BTree.blk c).kinds t 0 ++ [Token.semi]).length =
      34 + ((BTree.blk c).kinds t 0).length + 1 by simp; omega]
    exact StmtBlockParse.BlkSeq.blockSemi hdo rfl (by simp [BTree.kinds])
      (by rwa [show n - 64 * c.size - 16 + 64 * c.size + 16 = n by omega] at hx) hq
      (StmtBlockParse.BlkSeq.nil _)
  · have hnb : e.isBlk = false := by simpa using hb'
    obtain ⟨x, hst, hxw⟩ := stmt_seq t (N := n - 4) hnb h34 (fun c u r' j hj hu => by
      obtain ⟨x, k, hx, hxw, hxk⟩ := (frun_b t (ts := ts) e.size).1 e (le_refl _)
        (n - 4 - 64 * e.size + c) 0 u r' j hj hu
      exact ⟨x, k, by rwa [show n - 4 - 64 * e.size + c + 64 * e.size = n - 4 + c by omega] at hx,
        hxw, hxk⟩)
    rw [show n = n - 4 + 4 by omega] at *
    obtain ⟨t0, r0, q, hd0, hh, hiq, hstq, ⟨r', hq⟩, hnil⟩ := hst
    refine ⟨[x], [false], ?_, by simp [hxw]⟩
    have hnil' : 34 + (e.stmtKinds t ++ [Token.semi]).length = q + 1 := by
      rw [← hnil]; simp; omega
    rw [hnil']
    exact StmtBlockParse.BlkSeq.stmt hd0 hh hiq hstq hq (StmtBlockParse.BlkSeq.nil _)

/-! ## The source prefix -/

theorem sourcePrefix_b (t : IntType) (e : BTree) :
    ∃ str p, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (bAst t e) := by
  obtain ⟨ts, hl, hk⟩ := lex_bModule t e
  obtain ⟨p, hp, hrel⟩ := parseTokens_b t e hk
  refine ⟨String.ofList ((modPrefix t).toList ++ e.stmtText t 1 ++ ";\n}\n".toList), p,
    decompile_b t e, ?_, by simp only [parseString, parseBytes, hl, hp], ?_⟩
  · rw [ast_b]; exact render_bModule t e
  · rw [ast_b]
    unfold SameUpToLoc
    rw [← relocModule_relocModule ⟨0, 0⟩ Loc.dummy p, hrel]

theorem roundTrip_sourcePrefix_b (t : IntType) (e : BTree) :
    ∃ p, RoundTrip.sourcePrefix (bMod t e) = .ok p ∧ SameUpToLoc p (bAst t e) := by
  obtain ⟨str, p, hd, hr, hp, hsame⟩ := sourcePrefix_b t e
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, hd, hr, hp, Except.mapError, bind, Except.bind]

theorem noRot_of_ok : ∀ e : BTree, e.Ok = true → e.NoRot = true
  | .local _, _ => rfl
  | .blk e, h => noRot_of_ok e h
  | .bin o a b, h => by
    simp only [BTree.Ok, BTree.NoRot, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨⟨h.1.1.1, noRot_of_ok a h.1.2⟩, noRot_of_ok b h.2⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP

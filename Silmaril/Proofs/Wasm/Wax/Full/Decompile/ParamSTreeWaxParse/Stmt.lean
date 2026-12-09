module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse.Split
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms

/-! # Adapt expression and block cursors to production statements and modules -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The expression part of the recursive parser, with its statement-relevant kind guarantee. -/
def ExprCursor (e : STree) : Prop :=
  ∀ (ts : Array LToken) (n p i : Nat) (u : Token) (r : List Token),
    64 * e.nodeCount ≤ n → p ≤ 13 → StopsExt p u →
    (KL ts).drop i = e.kinds p ++ u :: r →
    ∃ x k, frun (expr ts n p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (e.isBlockLike = false → k = .plain ∨ k = .call)

/-- The block-instruction part is needed only for bare `do` and `if`. -/
def BlockCursor (e : STree) : Prop :=
  e.isBlockLike = true →
  ∀ (ts : Array LToken) (n i : Nat) (u : Token) (r : List Token),
    64 * e.nodeCount + 16 ≤ n → (KL ts).drop i = e.kinds 0 ++ u :: r →
    ∃ x, frun (blockInstr ts n) i = .ok (x, i + (e.kinds 0).length) ∧
      relocInstr Loc.dummy x = e.wax

private theorem nodes_pos (e : STree) : 0 < e.nodeCount := by
  cases e <;> simp [STree.nodeCount]

private theorem nodes_le_stmtKinds (e : STree) : e.nodeCount ≤ e.stmtKinds.length := by
  have h := nodes_le_kinds e 1
  unfold STree.stmtKinds stParenKinds
  split <;> simp_all
  omega

private def NotAssign (u : Token) : Prop := u ≠ .equal ∧ compoundOp? u = none

private theorem binTok_notAssign (o : IntBinOp) : NotAssign (binTok o) := by
  cases o <;> (try cases ‹Signedness›) <;> simp [NotAssign, binTok, compoundOp?]

private def PlainLead (ks : List Token) : Prop :=
  (∃ r, ks = .lparen :: r) ∨ (∃ x u r, ks = .ident x :: u :: r ∧ NotAssign u)

/-- The first token is either `(` or an identifier with non-assignment lookahead. -/
private theorem plainLead (e : STree) (p : Nat) {u : Token} (r : List Token)
    (hu : NotAssign u) (hb : e.isBlockLike = false) (hw : e.startsWithBlock = false) :
    PlainLead (e.kinds p ++ u :: r) := by
  induction e generalizing p u r with
  | «local» k => exact Or.inr ⟨_, _, _, rfl, hu⟩
  | blk | ite => contradiction
  | bin o a b iha _ =>
    obtain ⟨ha, hwa⟩ := Bool.or_eq_false_iff.mp hw
    by_cases hp : binLvl o < p
    · have hd : decide (binLvl o < p) = true := decide_eq_true hp
      simp only [STree.kinds, stParenKinds, hd]
      exact Or.inl ⟨_, rfl⟩
    · have hd : decide (binLvl o < p) = false := decide_eq_false hp
      simp only [STree.kinds, stParenKinds, hd, Bool.false_eq_true, ite_false]
      by_cases hr : isRot o = true
      · simpa [hr, List.append_assoc] using
          iha 13 (.ident (rotName o) :: .lparen :: (b.kinds 2 ++ .rparen :: u :: r))
            (u := .dot) ⟨by decide, rfl⟩ ha hwa
      · simpa [hr, List.append_assoc] using
          iha (binLvl o) (b.kinds (binLvl o + 1) ++ u :: r) (u := binTok o)
            (binTok_notAssign o) ha hwa

private theorem blockLead (e : STree) (h : e.isBlockLike = true) (suffix : List Token) :
    ∃ t r, e.kinds 0 ++ suffix = t :: r ∧ startsBlockInstr t = true := by
  cases e with
  | blk => exact ⟨.do_, _, rfl, rfl⟩
  | ite => exact ⟨.if_, _, rfl, rfl⟩
  | «local» | bin => contradiction

private theorem block_noWrap (e : STree) (h : e.isBlockLike = true) :
    e.startsWithBlock = false := by
  cases e <;> first | rfl | contradiction

private theorem semi_stops : StopsExt 0 .semi := Or.inl (Or.inl (by simp))
private theorem rparen_stops : StopsExt 0 .rparen := Or.inl (Or.inl (by simp))

private theorem paren_stmtHead : StmtHead .lparen := by
  simp [StmtHead, startsExpr, startsBlockInstr]

private theorem wrapStatement {ts : Array LToken} {i n : Nat} {ks r : List Token}
    {x : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = (.lparen :: (ks ++ [.rparen])) ++ .semi :: r)
    (hx : frun (expr ts n 0 false) (i + 1) = .ok ((x, k), i + 1 + ks.length)) :
    frun (statement ts (n + 4)) i = .ok (x, i + (.lparen :: (ks ++ [.rparen])).length) := by
  have h0 : (KL ts).drop i = .lparen :: (ks ++ .rparen :: .semi :: r) := by
    simpa [List.append_assoc] using h
  have h1 := fdrop_succ h0
  have hclose := fdrop_add h1
  have hop := CTreeLeafParse.operand_paren_any h0 hx hclose
  have hsemi := fdrop_succ hclose
  obtain ⟨s, hs⟩ := frun_startPos ts i
  have ht := exprTail_stopsExt (n := n) (s := s) (lhs := x) (k := .plain) hsemi semi_stops
  have he : frun (expr ts (n + 2) 0 false) i = .ok ((x, .plain), i + 1 + ks.length + 1) := by
    simp only [expr, frun_bind, hs, hop, ht]
  have hstmt := statement_lit h0 (Or.inr (Or.inl rfl)) he (Or.inl rfl)
  convert hstmt using 3
  simp
  omega

/-- Prepend the tree as one production statement, keeping the given following `BlkSeq`. -/
theorem stmtCursor_st (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e) :
    StmtCursor (stStmt e) := by
  intro ts n i j r es bs hn h htail
  change 64 * e.nodeCount + 16 ≤ n at hn
  change (KL ts).drop i = e.stmtKinds ++ .semi :: r at h
  change BlkSeq ts n (i + e.stmtKinds.length + 1) es bs j at htail
  change ∃ y b, BlkSeq ts n i (y :: es) (b :: bs) j ∧ relocInstr Loc.dummy y = e.wax
  have hq := fdrop_add h
  have hiq : i < i + e.stmtKinds.length := by
    have := nodes_pos e
    have := nodes_le_stmtKinds e
    omega
  by_cases hb : e.isBlockLike = true
  · have hks : e.stmtKinds = e.kinds 0 := by
      simp [STree.stmtKinds, stParenKinds, block_noWrap e hb, kinds_low e 1 (by decide)]
    rw [hks] at h
    obtain ⟨t, tail, hhead, ht⟩ := blockLead e hb (.semi :: r)
    obtain ⟨x, hx, hxw⟩ := hblock hb ts n i .semi r hn h
    exact ⟨x, true, .blockSemi (h.trans hhead) ht hiq (by simpa [hks] using hx) hq htail, hxw⟩
  · have hb' : e.isBlockLike = false := Bool.eq_false_iff.mpr hb
    by_cases hw : e.startsWithBlock = true
    · have hks : e.stmtKinds = .lparen :: (e.kinds 0 ++ [.rparen]) := by
        simp [STree.stmtKinds, stParenKinds, hw, kinds_low e 1 (by decide)]
      have h0 : (KL ts).drop i = .lparen :: (e.kinds 0 ++ .rparen :: .semi :: r) := by
        simpa [hks, List.append_assoc] using h
      obtain ⟨x, k, hx, hxw, _⟩ := hexpr ts (n - 4) 0 (i + 1) .rparen (.semi :: r)
        (by omega) (by decide) rparen_stops (fdrop_succ h0)
      have hstmt := wrapStatement (by simpa [hks] using h) hx
      rw [show n - 4 + 4 = n by omega, ← hks] at hstmt
      exact ⟨x, false, .stmt h0 paren_stmtHead hiq hstmt hq htail, hxw⟩
    · have hw' : e.startsWithBlock = false := Bool.eq_false_iff.mpr hw
      have hks : e.stmtKinds = e.kinds 0 := by
        simp [STree.stmtKinds, stParenKinds, hw', kinds_low e 1 (by decide)]
      rw [hks] at h
      obtain ⟨x, k, hx, hxw, hk⟩ := hexpr ts (n - 2) 0 i .semi r (by omega)
        (by decide) semi_stops h
      rw [← hks] at hx
      have hf : n - 2 + 2 = n := by omega
      rcases plainLead e 0 r (u := .semi) ⟨by decide, rfl⟩ hb' hw' with
        ⟨tail, hhead⟩ | ⟨name, u, tail, hhead, hu, hcomp⟩
      · have h0 := h.trans hhead
        have hstmt := statement_lit h0 (Or.inr (Or.inl rfl)) hx (hk hb')
        exact ⟨x, false, .stmt h0 paren_stmtHead hiq (by simpa [hf] using hstmt) hq htail, hxw⟩
      · have h0 := h.trans hhead
        have hstmt := statement_ident h0 hu hcomp hx (hk hb')
        exact ⟨x, false, .stmt h0 (stmtHead_ident name) hiq (by simpa [hf] using hstmt) hq htail, hxw⟩

/-- The recursive block proof can use this on a child to read a singleton body. -/
theorem singleton_st (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e)
    {ts : Array LToken} {n i : Nat} {r : List Token} (hn : 64 * e.nodeCount + 16 ≤ n)
    (h : (KL ts).drop i = e.stmtKinds ++ .semi :: r) :
    ∃ y b, BlkSeq ts n i [y] [b] (i + e.stmtKinds.length + 1) ∧ relocInstr Loc.dummy y = e.wax :=
  stmtCursor_st e hexpr hblock ts n i _ r [] [] hn h (.nil _)

/-- The statement contracts for production rendering, lexing and parsing. -/
theorem stmtRT_st (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e) : StmtRT (stStmt e) := by
  refine ⟨?_, stmtLex_st e 1, ?_, stmtCursor_st e hexpr hblock⟩
  · rw [show (stStmt e).wax = e.wax from rfl, render_stStmt]
    apply congrArg Except.ok
    apply String.ext
    simp [stStmt, String.toList_append, bIndent]
  · have := nodes_le_stmtKinds e
    change 64 * e.nodeCount + 16 ≤ 64 * (e.stmtKinds.length + 1)
    omega

/-- Parse the canonical module from the kinds given by the production lexer. -/
theorem parseTokens_stModule (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e)
    {ts : Array LToken} (ht : (KL ts) = boundModKinds .i32 (e.stmtKinds ++ [.semi])) :
    ∃ m, parseTokens ts = .ok m ∧ relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] := by
  have hprefix : (KL ts).drop 0 = boundPrefixKinds .i32 ++ e.stmtKinds ++ [.semi, .rbrace, .eof] := by
    simpa [boundModKinds, List.append_assoc] using ht
  have hbody : (KL ts).drop 34 = e.stmtKinds ++ .semi :: [.rbrace, .eof] := by
    apply fdrop_add (l := boundPrefixKinds .i32) (i := 0)
    simpa only [List.append_assoc] using hprefix
  have hb : BoundBlksFrom ts (e.stmtKinds ++ [.semi]) [e.wax] (64 * e.nodeCount + 16) := by
    intro n hn
    obtain ⟨x, b, hs, hx⟩ := singleton_st e hexpr hblock hn hbody
    exact ⟨[x], [b], by simpa [Nat.add_assoc] using hs, by simp [hx]⟩
  have hts := congrArg List.length ht
  simp [KL, boundModKinds, boundPrefixKinds] at hts
  have hn := nodes_le_stmtKinds e
  exact parseTokens_boundBlk hb (by omega) ht

/-- The rendered text of the canonical module parses with the production byte parser. -/
theorem parseBytes_stModule (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e) :
    ∃ m, parseBytes (stModuleText e).toUTF8 = .ok m ∧
      relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] := by
  obtain ⟨ts, hlex, ht⟩ := lex_stModule e
  simpa only [parseBytes, hlex] using parseTokens_stModule e hexpr hblock ht

/-- Render and parse the canonical module, preserving the AST up to source locations. -/
theorem parseString_render_stModule (e : STree) (hexpr : ExprCursor e) (hblock : BlockCursor e) :
    ∃ m, Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      parseString (stModuleText e) = .ok m ∧
      relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] := by
  obtain ⟨m, hp, hm⟩ := parseBytes_stModule e hexpr hblock
  exact ⟨m, render_stModule e, hp, hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

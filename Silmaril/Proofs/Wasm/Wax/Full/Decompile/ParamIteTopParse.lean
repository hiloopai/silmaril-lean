module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeStopExt
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockSource

@[expose] public section

/-! # Proofs: production parse of the `IteTop` module's tokens -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse (sty sty_full sty_name)

variable (t : IntType)

/-- **One tree statement `e;`** as a one-item `BlkSeq`, whatever follows the `;`. -/
theorem blkSeq_stmt {ts : Array LToken} (e : BTree) {n j : Nat} {r : List Token}
    (hn : 64 * e.size + 20 ≤ n) (h : (KL ts).drop j = e.stmtKinds t ++ .semi :: r) :
    ∃ y bs, StmtBlockParse.BlkSeq ts n j [y] bs (j + (e.stmtKinds t).length + 1) ∧
      relocInstr Loc.dummy y = e.wax t := by
  by_cases hb' : e.isBlk = true
  · obtain ⟨c, rfl⟩ : ∃ c, e = .blk c := by
      cases e with
      | blk c => exact ⟨c, rfl⟩
      | _ => simp [BTree.isBlk] at hb'
    have hsk : (BTree.blk c).stmtKinds t = (BTree.blk c).kinds t 0 := rfl
    rw [hsk] at h ⊢
    obtain ⟨x, hx, hxw⟩ := (frun_b t (ts := ts) c.size).2 c (le_refl _)
      (n - 64 * c.size - 16) j _ h
    have hdo : (KL ts).drop j = .do_ :: (([Token.ident (tyName t), .lbrace] ++
        c.stmtKinds t ++ [.semi, .rbrace]) ++ .semi :: r) := by
      rw [h]; simp [BTree.kinds, BTree.stmtKinds]
    have hq : (KL ts).drop (j + ((BTree.blk c).kinds t 0).length) = .semi :: r := fdrop_add h
    have hcs : c.size + 1 = (BTree.blk c).size := rfl
    refine ⟨x, [true], ?_, hxw⟩
    exact StmtBlockParse.BlkSeq.blockSemi hdo rfl (by simp [BTree.kinds])
      (by rwa [show n - 64 * c.size - 16 + 64 * c.size + 16 = n by omega] at hx) hq
      (StmtBlockParse.BlkSeq.nil _)
  · have hnb : e.isBlk = false := by simpa using hb'
    obtain ⟨x, hst, hxw⟩ := stmt_seq t (N := n - 4) hnb h (fun c u r' j' hj hu => by
      obtain ⟨x, k, hx, hxw, hxk⟩ := (frun_b t (ts := ts) e.size).1 e (le_refl _)
        (n - 4 - 64 * e.size + c) 0 u r' j' hj hu
      exact ⟨x, k, by rwa [show n - 4 - 64 * e.size + c + 64 * e.size = n - 4 + c by omega] at hx,
        hxw, hxk⟩)
    rw [show n = n - 4 + 4 by omega]
    obtain ⟨t0, r0, q, hd0, hh, hiq, hstq, ⟨r', hq⟩, hnil⟩ := hst
    refine ⟨x, [false], ?_, hxw⟩
    rw [show j + (e.stmtKinds t).length + 1 = q + 1 from hnil]
    exact StmtBlockParse.BlkSeq.stmt hd0 hh hiq hstq hq (StmtBlockParse.BlkSeq.nil _)

/-- A braced body `{ e; }`'s `stmtList`, ending at the `}`. -/
theorem stmtList_body {ts : Array LToken} (e : BTree) {n j : Nat} {r : List Token}
    (hn : 64 * e.size + 20 ≤ n) (h : (KL ts).drop j = e.stmtKinds t ++ .semi :: .rbrace :: r) :
    ∃ y, frun (stmtList ts (n + 1)) j = .ok ([y], j + (e.stmtKinds t).length + 1) ∧
      relocInstr Loc.dummy y = e.wax t := by
  obtain ⟨y, bs, hs, hy⟩ := blkSeq_stmt t e hn h
  have hr : (KL ts).drop (j + (e.stmtKinds t).length + 1) = .rbrace :: r :=
    fdrop_succ (fdrop_add h)
  exact ⟨y, StmtBlockParse.stmtList_blk hs hr, hy⟩

theorem reloc_ite (c' y₁ y₂ : Instr Loc) (l₁ l₂ l : Loc) (c a b : BTree)
    (hc : relocInstr Loc.dummy c' = c.wax .i32) (h₁ : relocInstr Loc.dummy y₁ = a.wax .i32)
    (h₂ : relocInstr Loc.dummy y₂ = b.wax .i32) :
    relocInstr Loc.dummy (mkI (.if_ none { params := [], results := [(sty .i32).full] } c'
      ⟨[y₁], l₁⟩ (some ⟨[y₂], l₂⟩)) l) = iWax c a b := by
  rw [sty_full]
  simp [mkI, iWax, relocInstr, relocDesc, Convert.mk, Convert.L, Instr.noLoc, Instr.ofDesc,
    Located.noLoc, relocFuncType, relocBlock, relocOptBlock, relocInstrs, relocHints, hc, h₁, h₂,
    Convert.numType, relocValType]

/-- **The `if` statement** `if C => i32 { A; } else { B; }` over `BTree` parts, read by
production `blockInstr`. -/
theorem blockInstr_ite {ts : Array LToken} (c a b : BTree) (n i : Nat) (r : List Token)
    (h : (KL ts).drop i = [Token.if_] ++ c.kinds .i32 2 ++
      [.fatarrow, .ident (tyName .i32), .lbrace] ++
      a.stmtKinds .i32 ++ [.semi, .rbrace, .else_, .lbrace] ++ b.stmtKinds .i32 ++
      [.semi, .rbrace] ++ r) :
    ∃ x, frun (blockInstr ts (n + 64 * (c.size + a.size + b.size) + 23)) i =
        .ok (x, i + ([Token.if_] ++ c.kinds .i32 2 ++
        [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++
          a.stmtKinds .i32 ++ [.semi, .rbrace, .else_, Token.lbrace] ++ b.stmtKinds .i32 ++
          [Token.semi, .rbrace]).length) ∧
      relocInstr Loc.dummy x = iWax c a b := by
  have hc0 : c.kinds .i32 2 = c.kinds .i32 0 := EBlockLex.kinds_low .i32 c 2 (by omega)
  rw [hc0] at h ⊢
  set M := n + 64 * (c.size + a.size + b.size) + 20 with hM
  have h0 : (KL ts).drop i = .if_ :: (c.kinds .i32 0 ++ .fatarrow :: .ident (sty .i32).name ::
      .lbrace :: (a.stmtKinds .i32 ++ .semi :: .rbrace :: .else_ :: .lbrace ::
        (b.stmtKinds .i32 ++ .semi :: .rbrace :: r))) := by
    rw [h, sty_name]; simp
  have h1 := fdrop_succ h0
  obtain ⟨cx, ck, hcx, hcw, -⟩ := BTreeStopExt.frun_expr_bTree_ext .i32 (ts := ts) c
    (n + 64 * (a.size + b.size) + 22) 0 .fatarrow _ (i + 1) h1 (Or.inr (by simp))
  have hcx' : frun (expr ts (M + 1 + 1) 0 false) (i + 1) =
      .ok ((cx, ck), i + 1 + (c.kinds .i32 0).length) := by
    rwa [show M + 1 + 1 = n + 64 * (a.size + b.size) + 22 + 64 * c.size by omega]
  have hq := fdrop_add h1
  have hA : (KL ts).drop (i + 1 + (c.kinds .i32 0).length + 3) = a.stmtKinds .i32 ++
      .semi :: .rbrace :: (.else_ :: .lbrace :: (b.stmtKinds .i32 ++ .semi :: .rbrace :: r)) :=
    fdrop_succ (fdrop_succ (fdrop_succ hq))
  obtain ⟨y₁, hy₁, hw₁⟩ := stmtList_body .i32 a (n := M) (by omega) hA
  set j₁ := i + 1 + (c.kinds .i32 0).length + 3 + (a.stmtKinds .i32).length + 1 with hj₁
  have hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace ::
      (b.stmtKinds .i32 ++ .semi :: .rbrace :: r) := fdrop_succ (fdrop_add hA)
  have hB : (KL ts).drop (j₁ + 3) = b.stmtKinds .i32 ++ .semi :: .rbrace :: r :=
    fdrop_succ (fdrop_succ (fdrop_succ hr₁))
  obtain ⟨y₂, hy₂, hw₂⟩ := stmtList_body .i32 b (n := M) (by omega) hB
  have hr₂ : (KL ts).drop (j₁ + 3 + (b.stmtKinds .i32).length + 1) = .rbrace :: r :=
    fdrop_succ (fdrop_add hB)
  obtain ⟨l₁, l₂, l, hif⟩ := BlockParse.blockInstr_if_typed (T := sty .i32) (n := M + 1) h0 hcx'
    hq hy₁ hr₁ hy₂ hr₂
  refine ⟨_, ?_, reloc_ite _ _ _ l₁ l₂ l c a b hcw hw₁ hw₂⟩
  rw [show n + 64 * (c.size + a.size + b.size) + 23 = M + 1 + 2 by omega, hif]
  congr 2
  simp [hj₁]; omega

/-- **The module**, from the token kinds of its `if` body statement and `;`. -/
theorem parseTokens_ite {ts : Array LToken} (c a b : BTree)
    (h : ts.toList.map (·.tok) = boundModKinds .i32 (([Token.if_] ++ c.kinds .i32 2 ++
      [.fatarrow, .ident (tyName .i32), .lbrace] ++ a.stmtKinds .i32 ++
      [.semi, .rbrace, .else_, .lbrace] ++ b.stmtKinds .i32 ++ [.semi, .rbrace]) ++ [.semi])) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst .i32 [iWax c a b] := by
  have hc := EBlockSourceP.size_le_kinds .i32 2 c
  have ha := EBlockSourceP.size_le_stmtKinds .i32 a
  have hb := EBlockSourceP.size_le_stmtKinds .i32 b
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  refine BoundBlkParse.parseTokens_boundBlk (d := 64 * (c.size + a.size + b.size) + 23)
    (fun n hn => ?_) (by omega) h
  have h34 : (KL ts).drop 34 = [Token.if_] ++ c.kinds .i32 2 ++
      [.fatarrow, .ident (tyName .i32), .lbrace] ++ a.stmtKinds .i32 ++
      [.semi, .rbrace, .else_, .lbrace] ++ b.stmtKinds .i32 ++ [.semi, .rbrace] ++
      (.semi :: [.rbrace, .eof]) := by
    have h' : KL ts = boundPrefixKinds .i32 ++ (((([Token.if_] ++ c.kinds .i32 2 ++
        [.fatarrow, .ident (tyName .i32), .lbrace] ++ a.stmtKinds .i32 ++
        [.semi, .rbrace, .else_, .lbrace] ++ b.stmtKinds .i32 ++ [.semi, .rbrace]) ++ [.semi]))
        ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  obtain ⟨x, hx, hxw⟩ := blockInstr_ite c a b (n - 64 * (c.size + a.size + b.size) - 23) 34 _ h34
  rw [show n - 64 * (c.size + a.size + b.size) - 23 + 64 * (c.size + a.size + b.size) + 23 = n
    by omega] at hx
  have hq := fdrop_add h34
  refine ⟨[x], [true], ?_, by simp [hxw]⟩
  have hl : 34 + (([Token.if_] ++ c.kinds .i32 2 ++
        [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++
      a.stmtKinds .i32 ++ [.semi, .rbrace, .else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, .rbrace]) ++ [Token.semi]).length =
      34 + ([Token.if_] ++ c.kinds .i32 2 ++
        [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++
      a.stmtKinds .i32 ++ [.semi, .rbrace, .else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, .rbrace]).length + 1 := by
    rw [List.length_append, List.length_singleton]; omega
  rw [hl]
  exact StmtBlockParse.BlkSeq.blockSemi h34 rfl (by simp) hx hq (StmtBlockParse.BlkSeq.nil _)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse

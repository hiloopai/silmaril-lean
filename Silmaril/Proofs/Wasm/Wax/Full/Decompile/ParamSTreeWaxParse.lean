module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse.Expr
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse.Stmt
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms

/-! # Structural cursor induction and the production source round trip -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

private def ExprBound (e : STree) : Prop :=
  ∀ (ts : Array LToken) (n p : Nat), 64 * e.nodeCount ≤ n → ExprAt ts e n p

private def BlockBound (e : STree) : Prop :=
  e.isBlockLike = true → ∀ (ts : Array LToken) (n : Nat), 64 * e.nodeCount ≤ n + 32 → BlockAt ts e n

private theorem exprCursor_of {e : STree} (he : ExprBound e) : ExprCursor e := by
  intro ts n p i u r hn _ hu h
  exact he ts n p hn u r i h hu

private theorem blockCursor_of {e : STree} (hb : BlockBound e) : BlockCursor e := by
  intro hl ts n i u r hn h
  exact hb hl ts n (by omega) (u :: r) i h

private theorem body_of {ts : Array LToken} {e : STree} {n : Nat} (hn : 64 * e.nodeCount + 16 ≤ n)
    (he : ExprBound e) (hb : BlockBound e) : BodyAt ts e (n + 1) := by
  intro r i h
  obtain ⟨x, b, hx, hw⟩ := singleton_st e (exprCursor_of he) (blockCursor_of hb) hn h
  exact ⟨x, StmtBlockParse.stmtList_blk hx (fdrop_succ (fdrop_add h)), hw⟩

private theorem block_step (e : STree)
    (ih : ∀ b : STree, b.nodeCount < e.nodeCount → ExprBound b ∧ BlockBound b) : BlockBound e := by
  intro hl ts n hn
  cases e with
  | «local» | bin => contradiction
  | blk b =>
    have hn' : 64 * b.nodeCount + 16 ≤ n - 3 := by simp [STree.nodeCount] at hn; omega
    obtain ⟨he, hb⟩ := ih b (by simp [STree.nodeCount])
    have hdo := block_do (ts := ts) (body_of hn' he hb)
    rwa [show n - 3 + 1 + 2 = n by omega] at hdo
  | ite c a b =>
    have hnc : 64 * c.nodeCount ≤ n - 3 + 1 + 1 := by simp [STree.nodeCount] at hn; omega
    have hna : 64 * a.nodeCount + 16 ≤ n - 3 := by simp [STree.nodeCount] at hn; omega
    have hnb : 64 * b.nodeCount + 16 ≤ n - 3 := by simp [STree.nodeCount] at hn; omega
    obtain ⟨hce, _⟩ := ih c (by simp [STree.nodeCount]; omega)
    obtain ⟨hae, hab⟩ := ih a (by simp [STree.nodeCount]; omega)
    obtain ⟨hbe, hbb⟩ := ih b (by simp [STree.nodeCount]; omega)
    have hif := block_ite (hce ts _ 0 hnc) (body_of hna hae hab) (body_of hnb hbe hbb)
    rwa [show n - 3 + 1 + 2 = n by omega] at hif

private theorem expr_step (e : STree) (hb : BlockBound e)
    (ih : ∀ b : STree, b.nodeCount < e.nodeCount → ExprBound b ∧ BlockBound b) : ExprBound e := by
  have hunwrap (ts : Array LToken) (N p : Nat) (hN : 64 * e.nodeCount ≤ N + 5)
      (hopen : ∀ o a b, e = .bin o a b → ¬ binLvl o < p) : ExprAt ts e (N + 3) p := by
    apply expr_unwrapped e hopen
    · intro b hlt c q
      exact (ih b hlt).1 ts (N + c) q (by omega)
    · intro b hsmall hblk
      rcases hsmall with rfl | hlt
      · exact hb hblk ts (N + 1) (by omega)
      · exact (ih b hlt).2 hblk ts (N + 1) (by omega)
  intro ts n p hn
  have hpos : 0 < e.nodeCount := by cases e <;> simp [STree.nodeCount]
  by_cases hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p
  · have hin := hunwrap ts (n - 5) 0 (by omega) (fun _ _ _ _ => Nat.not_lt_zero _)
    have hx := expr_wrapped hp hin
    rwa [show n - 5 + 3 + 2 = n by omega] at hx
  · have hx := hunwrap ts (n - 3) p (by omega) (fun o a b h ho => hp ⟨o, a, b, h, ho⟩)
    rwa [show n - 3 + 3 = n by omega] at hx

/-- Descend through structural children; for a bare structured primary prove its block first. -/
private theorem cursor_bounds (e : STree) : ExprBound e ∧ BlockBound e := by
  have hb := block_step e (fun b h => cursor_bounds b)
  exact ⟨expr_step e hb (fun b h => cursor_bounds b), hb⟩
termination_by e.nodeCount

theorem exprCursor_st (e : STree) : ExprCursor e := exprCursor_of (cursor_bounds e).1

theorem blockCursor_st (e : STree) : BlockCursor e := blockCursor_of (cursor_bounds e).2

theorem stmtRT (e : STree) : FnBodyRoundTrip.StmtRT (stStmt e) :=
  stmtRT_st e (exprCursor_st e) (blockCursor_st e)

theorem parseTokens (e : STree) {ts : Array LToken}
    (ht : KL ts = boundModKinds .i32 (e.stmtKinds ++ [.semi])) :
    ∃ m, Silmaril.Wasm.Wax.Full.parseTokens ts = .ok m ∧
      relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] :=
  parseTokens_stModule e (exprCursor_st e) (blockCursor_st e) ht

theorem parseString_render (e : STree) :
    ∃ m, Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
      parseString (stModuleText e) = .ok m ∧
      relocModule Loc.dummy m = boundModuleAst .i32 [e.wax] :=
  parseString_render_stModule e (exprCursor_st e) (blockCursor_st e)

theorem sourcePrefix (e : STree) :
    (RoundTrip.sourcePrefix (treeMod .i32 (stCode e))).map (relocModule Loc.dummy) =
      .ok (boundModuleAst .i32 [e.wax]) := by
  obtain ⟨m, hr, hp, hm⟩ := parseString_render e
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_stTree_bound e) hr hp]
  exact congrArg Except.ok hm

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxParse.Chain
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms

/-! # One production expression or structured-block parser step -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open ExprStopExt

private abbrev K (p : Nat) (e : STree) := e.kinds p

def ExprAt (ts : Array LToken) (e : STree) (n p : Nat) : Prop :=
  ∀ (u : Token) (r : List Token) (i : Nat), (KL ts).drop i = e.kinds p ++ u :: r →
    StopsExt p u → ∃ x k, frun (expr ts n p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (e.isBlockLike = false → k = .plain ∨ k = .call)

def BlockAt (ts : Array LToken) (e : STree) (n : Nat) : Prop :=
  ∀ (r : List Token) (i : Nat), (KL ts).drop i = e.kinds 0 ++ r →
    ∃ x, frun (blockInstr ts n) i = .ok (x, i + (e.kinds 0).length) ∧
      relocInstr Loc.dummy x = e.wax

def BodyAt (ts : Array LToken) (e : STree) (n : Nat) : Prop :=
  ∀ (r : List Token) (i : Nat), (KL ts).drop i = e.stmtKinds ++ .semi :: .rbrace :: r →
    ∃ x, frun (stmtList ts n) i = .ok ([x], i + e.stmtKinds.length + 1) ∧
      relocInstr Loc.dummy x = e.wax

theorem block_do {ts : Array LToken} {b : STree} {n : Nat} (hb : BodyAt ts b n) :
    BlockAt ts (.blk b) (n + 2) := by
  intro r i h
  have h0 : (KL ts).drop i = .do_ :: .ident "i32" :: .lbrace ::
      (b.stmtKinds ++ .semi :: .rbrace :: r) := by
    simpa [STree.kinds, STree.stmtKinds, stBracedKinds, List.append_assoc] using h
  have h3 := fdrop_succ (fdrop_succ (fdrop_succ h0))
  obtain ⟨x, hx, hw⟩ := hb r (i + 3) h3
  obtain ⟨lb, l, hdo⟩ := BlockParse.blockInstr_do_typed (T := .i32) h0 hx
    (fdrop_succ (fdrop_add h3))
  refine ⟨mkI (.block none { params := [], results := [SType.i32.full] } ⟨[x], lb⟩) l, ?_, ?_⟩
  · rw [hdo]
    simp [STree.kinds, STree.stmtKinds, stBracedKinds]; omega
  · simp [STree.wax, mkI, relocInstr, relocDesc, Convert.mk, Convert.L, Instr.noLoc,
      Instr.ofDesc, Located.noLoc, relocFuncType, relocBlock, relocInstrs, relocHints, hw,
      Convert.numType, relocValType, SType.full]

theorem block_ite {ts : Array LToken} {c a b : STree} {n : Nat}
    (hc : ExprAt ts c (n + 1) 0) (ha : BodyAt ts a n) (hb : BodyAt ts b n) :
    BlockAt ts (.ite c a b) (n + 2) := by
  intro r i h
  have h0 : (KL ts).drop i = .if_ :: (c.kinds 0 ++ .fatarrow :: .ident "i32" :: .lbrace ::
      (a.stmtKinds ++ .semi :: .rbrace :: .else_ :: .lbrace ::
        (b.stmtKinds ++ .semi :: .rbrace :: r))) := by
    simpa [STree.kinds, STree.stmtKinds, stBracedKinds, List.append_assoc,
      kinds_low c 2 (by decide)] using h
  have h1 := fdrop_succ h0
  obtain ⟨cx, ck, hcx, hcw, -⟩ := hc .fatarrow _ (i + 1) h1 (Or.inr (by simp))
  have hq := fdrop_add h1
  have hA := fdrop_succ (fdrop_succ (fdrop_succ hq))
  obtain ⟨ax, hax, haw⟩ := ha _ _ hA
  have hrA := fdrop_succ (fdrop_add hA)
  have hB := fdrop_succ (fdrop_succ (fdrop_succ hrA))
  obtain ⟨bx, hbx, hbw⟩ := hb _ _ hB
  have hrB := fdrop_succ (fdrop_add hB)
  obtain ⟨la, lb, l, hif⟩ := BlockParse.blockInstr_if_typed (T := .i32) h0 hcx hq hax hrA hbx hrB
  refine ⟨mkI (.if_ none { params := [], results := [SType.i32.full] } cx
    ⟨[ax], la⟩ (some ⟨[bx], lb⟩)) l, ?_, ?_⟩
  · rw [hif]
    simp [STree.kinds, STree.stmtKinds, stBracedKinds, kinds_low c 2 (by decide)]; omega
  · simp [STree.wax, mkI, relocInstr, relocDesc, Convert.mk, Convert.L, Instr.noLoc,
      Instr.ofDesc, Located.noLoc, relocFuncType, relocBlock, relocOptBlock, relocInstrs,
      relocHints, hcw, haw, hbw, Convert.numType, relocValType, SType.full]

theorem colon_not_mem : ∀ (e : STree) (p : Nat), Token.colon ∉ e.kinds p
  | .local _, _ => by simp [STree.kinds]
  | .bin o a b, p => by
    have ha := colon_not_mem a (binLvl o)
    have hb := colon_not_mem b (binLvl o + 1)
    have hrecv := colon_not_mem a 13
    have harg := colon_not_mem b 2
    have ht : Token.colon ≠ binTok o := by cases o <;> (try rename_i s; cases s) <;> decide
    simp only [STree.kinds, stParenKinds]
    split <;> split <;> simp_all
  | .blk e, _ => by
    have := colon_not_mem e 1
    simp only [STree.kinds, stBracedKinds, stParenKinds]
    split <;> simp_all
  | .ite c a b, _ => by
    have hc := colon_not_mem c 2
    have ha := colon_not_mem a 1
    have hb := colon_not_mem b 1
    simp only [STree.kinds, stBracedKinds, stParenKinds]
    split <;> split <;> simp_all

theorem arg_head : ∀ (e : STree) (p : Nat), ∃ t r, e.kinds p = t :: r ∧ t ≠ .rparen
  | .local _, _ => ⟨_, _, rfl, by simp⟩
  | .blk _, _ => ⟨_, _, rfl, by simp⟩
  | .ite .., _ => ⟨_, _, rfl, by simp⟩
  | .bin o a b, p => by
    simp only [STree.kinds, stParenKinds]
    split
    · exact ⟨_, _, rfl, by simp⟩
    · split
      · obtain ⟨t, r, hr, ht⟩ := arg_head a 13
        exact ⟨t, _, by rw [hr]; rfl, ht⟩
      · obtain ⟨t, r, hr, ht⟩ := arg_head a (binLvl o)
        exact ⟨t, _, by rw [hr]; rfl, ht⟩

theorem argList_one {ts : Array LToken} {m i : Nat} {b : STree} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = b.kinds 0 ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (b.kinds 0).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (b.kinds 0).length + 1) := by
  obtain ⟨t0, r0, h0, ht0⟩ := arg_head b 0
  have ⟨t1, r1, h1, ht1⟩ : ∃ t1 r1, r0 ++ .rparen :: rest = t1 :: r1 ∧ t1 ≠ .colon := by
    cases r0 with
    | nil => exact ⟨_, _, rfl, by simp⟩
    | cons t r =>
      have hn := colon_not_mem b 0
      rw [h0] at hn
      exact ⟨t, _, rfl, fun h => hn (by simp [h])⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by rw [hd, h0, List.cons_append, h1]
  exact ArgListParse.argList_seq ⟨⟨t0, t1, r1, hd1, ht0, ht1⟩, by rw [h0]; simp, ⟨k, he⟩,
    ⟨rest, fdrop_add hd⟩⟩

theorem split_primary : ∀ (p : Nat) (e : STree),
    (∃ k, (splitExpr p e).1 = .local k) ∨ (splitExpr p e).1.isBlockLike = true ∨
      ∃ o a b, (splitExpr p e).1 = .bin o a b ∧ binLvl o < (splitExpr p e).2.1
  | _, .local k => Or.inl ⟨k, rfl⟩
  | _, .blk _ | _, .ite .. => Or.inr (Or.inl rfl)
  | p, .bin o a b => by
    by_cases h : binLvl o < p
    · exact Or.inr (Or.inr ⟨o, a, b, by simp [splitExpr, h], by simp [splitExpr, h]⟩)
    · simpa [splitExpr, h] using split_primary (binLvl o) a

theorem split_empty {e : STree} {p : Nat} (h : (splitExpr p e).2.2 = []) :
    (splitExpr p e).1 = e := by
  cases e with
  | «local» | blk | ite => rfl
  | bin o a b =>
    by_cases h' : binLvl o < p
    · simp [splitExpr, h']
    · simp only [splitExpr, h', ite_false] at h
      split at h <;> simp at h

theorem paren_kinds (e : STree) {p : Nat}
    (hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p) :
    e.kinds p = .lparen :: (e.kinds 0 ++ [.rparen]) := by
  obtain ⟨o, a, b, rfl, h⟩ := hp
  simp [STree.kinds, stParenKinds, h]

theorem frun_expr_step {ts : Array LToken} (n p i : Nat) :
    frun (expr ts (n + 1) p false) i = frun (do
      let s ← startPos ts
      let (lhs, k) ← operand ts n
      exprTail ts n p false s lhs k) i := rfl

theorem operand_stBlock {ts : Array LToken} {e : STree} {n p i : Nat} {r : List Token}
    (hb : e.isBlockLike = true) (hB : BlockAt ts e n) (h : (KL ts).drop i = e.kinds p ++ r) :
    ∃ x, frun (operand ts (n + 1)) i = .ok ((x, .block), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax := by
  have hK : e.kinds p = e.kinds 0 := by cases e <;> simp_all [STree.isBlockLike, STree.kinds]
  obtain ⟨x, hx, hw⟩ := hB r i (by rwa [hK] at h)
  rw [← hK] at hx
  obtain ⟨t, rest, ht, hs⟩ : ∃ t rest, (KL ts).drop i = t :: rest ∧ startsBlockInstr t = true := by
    cases e with
    | blk => exact ⟨.do_, _, h, rfl⟩
    | ite => exact ⟨.if_, _, h, rfl⟩
    | «local» | bin => simp [STree.isBlockLike] at hb
  exact ⟨x, BlockOperandParse.operand_block ht hs hx, hw⟩

theorem operand_stParen {ts : Array LToken} {e : STree} {n p i : Nat} {r : List Token}
    (hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p)
    (hE : ExprAt ts e n 0) (h : (KL ts).drop i = e.kinds p ++ r) :
    ∃ x, frun (operand ts (n + 1)) i = .ok ((x, .plain), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax := by
  have h' : (KL ts).drop i = .lparen :: (e.kinds 0 ++ .rparen :: r) := by
    simpa [paren_kinds e hp, List.append_assoc] using h
  have hi := fdrop_succ h'
  obtain ⟨x, k, hx, hw, -⟩ := hE .rparen r (i + 1) hi (Or.inl (Or.inl (by simp)))
  refine ⟨x, ?_, hw⟩
  rw [CTreeLeafParse.operand_paren_any h' hx (fdrop_add hi)]
  simp [paren_kinds e hp]; omega

/-- One level of expression parsing, after the enclosing precedence parentheses are removed. -/
theorem expr_unwrapped {ts : Array LToken} {n : Nat} (e : STree) {p : Nat}
    (hopen : ∀ o a b, e = .bin o a b → ¬ binLvl o < p)
    (hE : ∀ b : STree, b.nodeCount < e.nodeCount → ∀ c q, ExprAt ts b (n + c) q)
    (hB : ∀ b, (b = e ∨ b.nodeCount < e.nodeCount) → b.isBlockLike = true → BlockAt ts b (n + 1)) :
    ExprAt ts e (n + 3) p := by
  intro u r i h hu
  let head := (splitExpr p e).1
  let q := (splitExpr p e).2.1
  let items := (splitExpr p e).2.2
  let tail := items.flatMap (Item.kinds K)
  have hk : e.kinds p = head.kinds q ++ tail := kinds_split p e
  have hd : (KL ts).drop i = head.kinds q ++ (tail ++ u :: r) := by
    rw [h, hk, List.append_assoc]
  obtain ⟨lhs, kl, hop, hlw, hkl⟩ : ∃ lhs kl,
      frun (operand ts (n + 2)) i = .ok ((lhs, kl), i + (head.kinds q).length) ∧
      relocInstr Loc.dummy lhs = head.wax ∧ (kl = .plain ∨ head.isBlockLike = true) := by
    rcases split_primary p e with ⟨k, hpk⟩ | hblk | hp
    · rw [show head = .local k from hpk] at hd ⊢
      obtain ⟨rest, hrest⟩ := tailKinds_cons K u r items
      have hd' : (KL ts).drop i = .ident (Convert.localName k.val) :: headTok K u items :: rest := by
        rw [hd, show tail ++ u :: r = _ from hrest]; rfl
      obtain ⟨l, hl⟩ := frun_operand_param (n := n + 1) hd' (identEnd_head_ext p u hu items)
      exact ⟨_, _, hl, rfl, Or.inl rfl⟩
    · have hbound : head = e ∨ head.nodeCount < e.nodeCount := by
        cases e with
        | «local» | blk | ite => exact Or.inl rfl
        | bin o a b => exact Or.inr (split_bin_primary_lt p o a b (hopen o a b rfl))
      obtain ⟨x, hx, hw⟩ := operand_stBlock hblk (hB head hbound hblk) hd
      exact ⟨x, _, hx, hw, Or.inr hblk⟩
    · have hlt : head.nodeCount < e.nodeCount := by
        cases e with
        | «local» | blk | ite => obtain ⟨o, a, b, he, _⟩ := hp; cases he
        | bin o a b => exact split_bin_primary_lt p o a b (hopen o a b rfl)
      obtain ⟨x, hx, hw⟩ := operand_stParen hp (hE head hlt 1 0) hd
      exact ⟨x, _, hx, hw, Or.inl rfl⟩
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨x, k, hx, hw, hkind⟩ := frun_splitExpr_tail e n (fun hd he => argList_one hd he)
    (fun b hb c q v rest j _ hj hv => by
      obtain ⟨x, k, hx, hw, -⟩ := hE b hb c q v rest j hj hv
      exact ⟨x, k, hx, hw⟩) p s lhs kl u r _ (fdrop_add hd) hu
  refine ⟨x, k, ?_, ?_, ?_⟩
  · have hx' : frun (exprTail ts (n + 2) p false s lhs kl) (i + (head.kinds q).length) =
        .ok ((x, k), i + (head.kinds q).length + tail.length) := hx
    rw [frun_expr_step]
    simp only [frun_bind, hs, hop, hx', hk, List.length_append, Nat.add_assoc]
  · rw [hw, hlw, wax_split p e]
  · intro he
    rcases hkind with hplain | hcall | ⟨hempty, rfl⟩
    · exact Or.inl hplain
    · exact Or.inr hcall
    · rcases hkl with rfl | hhead
      · exact Or.inl rfl
      · have heq : head = e := split_empty hempty
        rw [heq, he] at hhead
        cases hhead

theorem expr_wrapped {ts : Array LToken} {n : Nat} {e : STree} {p : Nat}
    (hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p) (hin : ExprAt ts e n 0) :
    ExprAt ts e (n + 2) p := by
  intro u r i h hu
  obtain ⟨x, hx, hw⟩ := operand_stParen hp hin h
  obtain ⟨s, hs⟩ := frun_startPos ts i
  refine ⟨x, .plain, ?_, hw, fun _ => Or.inl rfl⟩
  rw [frun_expr_step]
  simp only [frun_bind, hs, hx]
  exact exprTail_stopsExt (fdrop_add h) hu

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxParse

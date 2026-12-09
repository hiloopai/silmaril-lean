module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprTailKind
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamArgListParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the operator loop after an empty call `()`

`frun_exprTail_nil_items` reads `( )` and then any item list (`ExprLoop.Item`) after a primary:
production `exprTail` first takes its `(` step, where `argList` reads the empty argument list
(`ArgListParse.frun_argList_nil`), and the remaining iterations run `ExprLoop.items_loop` over the
rest of the range.

The shared loop (`ExprLoop`, `ExprTailKind`) is not edited. Its item type has no empty-call item,
and its `frun_exprTail_items_any` starts the loop at the first index. The loop-step facts are
restated here, verbatim from `ExprTailKind.frun_exprTail_items_any`, to feed `items_loop` from the
second index. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailNil

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind (argSeq_of_any)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons)

variable {α : Type}

/-- **An empty call, then any item list**: `exprTail` reads `( )` and the items after a
primary `lhs`, at any left-operand kind. -/
theorem frun_exprTail_nil_items {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc)
    (hK2 : ∀ b, K 2 b = K 0 b)
    (hArg : ∀ {m i : Nat} {b : α} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = K 0 b ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1))
    (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat)
    (h0 : (KL ts).drop i = .lparen :: .rparen :: (items.flatMap (Item.kinds K) ++ u :: r))
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + 2 + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x =
        items.foldl (Item.apply W) (Convert.mk (.call (relocInstr Loc.dummy lhs) [])) ∧
      (k' = .plain ∨ k' = .call) := by
  have h : (KL ts).drop (i + 2) = items.flatMap (Item.kinds K) ++ u :: r :=
    fdrop_succ (fdrop_succ h0)
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = u :: r →
      frun (etBody ts (N + 1) p s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    rcases hu with hm | ⟨q, bb, hq, hlt⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
    · simp only [etBody, frun_bind, hpk, htok, hq, hlt, ↓reduceIte]; rfl
  have hbin : ∀ j (st : St) i' o b v rest, G b → p ≤ binLvl o → isRot o = false →
      Stops (binLvl o + 1) v →
      (KL ts).drop i' = binTok o :: (K (binLvl o + 1) b ++ v :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (K (binLvl o + 1) b).length) ∧
        relocInstr Loc.dummy st'.1 = Item.apply W (relocInstr Loc.dummy st.1) (.binI o b) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' o b v rest hGb hp hr hs hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    obtain ⟨x, kx, hx, hw⟩ := IH b hGb 1 (binLvl o + 1) v rest (i' + 1)
      (by have := binLvl_le o hr; omega) (fdrop_succ hd) hs
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (K (binLvl o + 1) b).length)
    refine ⟨(mkI (.binOp ⟨bop o, lt.loc⟩ st.1 x) sp, .plain), ?_, ?_, Or.inl rfl⟩
    · have hnl : ¬ binLvl o < p := by omega
      simp only [etBody, frun_bind, hpk, htok, binOpOf_binTok o hr, hnl, ↓reduceIte, ha, hx,
        hsp, binLvl_ne4, Bool.false_eq_true]
      rfl
    · rw [Item.apply, binBody_nonrot o hr, ← hw]; rfl
  have hget : ∀ j (st : St) i' x rest, (KL ts).drop i' = .dot :: .ident x :: .lparen :: rest →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' = .ok (.yield st', i' + 2) ∧
        relocInstr Loc.dummy st'.1 =
          Item.apply W (relocInstr Loc.dummy st.1) (Item.getI (α := α) x) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' x rest hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    have h1 := fdrop_succ hd
    obtain ⟨lx, hi⟩ := frun_ident h1
    have h2 := fdrop_succ h1
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + 1)
    refine ⟨(mkI (.structGet st.1 ⟨x, lx⟩) sp, .plain), ?_, rfl, Or.inl rfl⟩
    simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.dot = none from rfl, ha,
      frun_accept_no (u := .descriptor) h1 (by simp),
      Bool.false_eq_true, ↓reduceIte, hi, frun_accept_no (u := .equal) h2 (by simp), hsp]
    rfl
  have hcall : ∀ j (st : St) i' b rest, G b →
      (KL ts).drop i' = .lparen :: (K 2 b ++ .rparen :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (K 2 b).length + 1) ∧
        relocInstr Loc.dummy st'.1 = Item.apply W (relocInstr Loc.dummy st.1) (.callI b) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' b rest hGb hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    have h1 : (KL ts).drop (i' + 1) = K 0 b ++ .rparen :: rest := by
      rw [fdrop_succ hd, hK2]
    obtain ⟨x, kx, hx, hw⟩ := IH b hGb 0 0 .rparen rest (i' + 1) (by omega) h1
      (Or.inl (by simp))
    have hal := hArg (m := N) h1 (by simpa using hx)
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (K 0 b).length + 1)
    refine ⟨(mkI (.call st.1 [x]) sp, .call), ?_, ?_, Or.inr rfl⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
        hal, hsp, hK2]
      rfl
    · simp only [Item.apply]; rw [← hw]; rfl
  have hcallL : ∀ j (st : St) i' b bs rest, (∀ c ∈ b :: bs, G c) →
      (∀ c ∈ b :: bs, PlainHeadK (K 0 c)) →
      (KL ts).drop i' = .lparen :: (argsKinds K b bs ++ .rparen :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (argsKinds K b bs).length + 1) ∧
        relocInstr Loc.dummy st'.1 = Item.apply W (relocInstr Loc.dummy st.1) (.callL b bs) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' b bs rest hGs hPs hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    obtain ⟨es, hes, hm⟩ := argSeq_of_any K W hK2 G N IH b bs (i' + 1) rest hGs hPs (fdrop_succ hd)
    have hal := ArgListParse.argList_seq hes
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (argsKinds K b bs).length + 1)
    refine ⟨(mkI (.call st.1 es) sp, .call), ?_, ?_, Or.inr rfl⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
        hal, hsp]
      rfl
    · simp only [Item.apply, ← hm]
      rw [← relocInstrs_map]; rfl
  -- the first iteration: `(`, then the empty argument list
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨_, ha, _⟩ := frun_advance h0
  have hal := Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse.frun_argList_nil (n := N)
    (fdrop_succ h0)
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1)
  have hfirst : frun (etBody ts (N + 1) p s 0 (lhs, k)) i =
      .ok (.yield (mkI (.call lhs []) sp, .call), i + 2) := by
    simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
      hal, hsp]
    rfl
  -- the remaining iterations
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le K items
  obtain ⟨st', hl, hw, hk'⟩ := items_loop K W (etBody ts (N + 1) p s)
    (fun st : St => relocInstr Loc.dummy st.1) (fun st : St => st.2 = .plain ∨ st.2 = .call)
    G p u r hstop hbin hget hcall hcallL items (mkI (.call lhs []) sp, .call) (i + 2)
    (List.range' 1 ts.size) h hc hG (by simp; omega) (Or.inr rfl)
  refine ⟨st'.1, st'.2, ?_, ?_, hk'⟩
  · rw [exprTail_eq, frun_bind, range_cons, frun_forIn_cons, hfirst]
    simp only [hl]
    rfl
  · rw [hw]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailNil

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprTailKind
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockParse
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: `exprTail` and the operator loop ending at a widened stop token -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)

variable {α : Type}

/-! ## The stop predicate -/

theorem stopsExt_of_stops {p : Nat} {u : Token} (h : Stops p u) : StopsExt p u := Or.inl h

theorem stopsExt_delim {u : Token} (h : u ∈ [.fatarrow, .lbrace, .else_]) (p : Nat) :
    StopsExt p u := Or.inr h

theorem stopsExt_mono {p q : Nat} {u : Token} (hpq : p ≤ q) : StopsExt p u → StopsExt q u
  | .inl h => .inl (CTreeLeafParse.stops_mono hpq h)
  | .inr h => .inr h

/-- `exprTail` stops at a `StopsExt` token: no step, input kept, cursor unmoved. -/
theorem frun_exprTail_stopsExt {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc}
    {k : Kind} {u : Token} {r : List Token} (h : (KL ts).drop i = u :: r) (hu : StopsExt mp u) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  rcases hu with hs | hd
  · exact CTreeLeafParse.exprTail_stops_at h hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact BlockParse.frun_exprTail_fatarrow h
    · exact BlockParse.frun_exprTail_lbrace h
    · exact BlockOperandParse.frun_exprTail_else h

/-! ## The chain condition with a widened final stop -/

theorem chainOkExt_of_chainOk (K : Nat → α → List Token) (p : Nat) (u : Token) :
    ∀ xs : List (Item α), ChainOk K p u xs → ChainOkExt K p u xs
  | [], _ => trivial
  | .binI _ _ :: xs, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, .inl h3, chainOkExt_of_chainOk K p u xs h4⟩
  | .getI _ :: xs, ⟨h1, h4⟩ => ⟨h1, chainOkExt_of_chainOk K p u xs h4⟩
  | .callI _ :: xs, h => chainOkExt_of_chainOk K p u xs h
  | .callL _ _ :: xs, ⟨h1, h⟩ => ⟨h1, chainOkExt_of_chainOk K p u xs h⟩

theorem chainOkExt_append (K : Nat → α → List Token) (p : Nat) (u : Token) :
    ∀ (xs ys : List (Item α)),
    ChainOkExt K p (headTok K u ys) xs → ChainOkExt K p u ys → ChainOkExt K p u (xs ++ ys)
  | [], ys, _, h => h
  | .binI o b :: xs, ys, ⟨h1, h2, h3, h4⟩, hy => by
    refine ⟨h1, h2, ?_, chainOkExt_append K p u xs ys h4 hy⟩
    cases xs with
    | nil => simpa [headTok] using h3
    | cons x xs =>
      obtain ⟨t, r, hx⟩ := item_kinds_cons K x
      have e : (x :: xs).append ys = x :: (xs ++ ys) := rfl
      simp only [e, headTok, hx, List.headD_cons] at h3 ⊢
      exact h3
  | .getI x :: xs, ys, ⟨⟨b, r, hr⟩, h4⟩, hy => by
    refine ⟨⟨b, r ++ ys, by simp [hr]⟩, chainOkExt_append K p u xs ys h4 hy⟩
  | .callI b :: xs, ys, h, hy => chainOkExt_append K p u xs ys h hy
  | .callL b bs :: xs, ys, ⟨h1, h⟩, hy => ⟨h1, chainOkExt_append K p u xs ys h hy⟩

theorem chainOkExt_mono (K : Nat → α → List Token) {p q : Nat} (hpq : p ≤ q) (u : Token) :
    ∀ xs : List (Item α), ChainOkExt K q u xs → ChainOkExt K p u xs
  | [], _ => trivial
  | .binI o b :: xs, ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, chainOkExt_mono K hpq u xs h4⟩
  | .getI x :: xs, ⟨h1, h4⟩ => ⟨h1, chainOkExt_mono K hpq u xs h4⟩
  | .callI b :: xs, h => chainOkExt_mono K hpq u xs h
  | .callL b bs :: xs, ⟨h1, h⟩ => ⟨h1, chainOkExt_mono K hpq u xs h⟩

/-! ## The loop, by the same induction as `ExprLoop.items_loop` -/

theorem items_loop_ext {β : Type} {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc) (f : Nat → β → P (ForInStep β))
    (WS : β → Instr Loc) (KS : β → Prop) (G : α → Prop) (p : Nat) (u : Token)
    (r : List Token)
    (hstop : ∀ j st i, (KL ts).drop i = u :: r → frun (f j st) i = .ok (.done st, i))
    (hbin : ∀ j st i o b v rest, G b → p ≤ binLvl o → isRot o = false →
      StopsExt (binLvl o + 1) v →
      (KL ts).drop i = binTok o :: (K (binLvl o + 1) b ++ v :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (K (binLvl o + 1) b).length) ∧
        WS st' = Item.apply W (WS st) (.binI o b) ∧ KS st')
    (hget : ∀ j st i x rest, (KL ts).drop i = .dot :: .ident x :: .lparen :: rest →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 2) ∧
        WS st' = Item.apply W (WS st) (Item.getI x) ∧ KS st')
    (hcall : ∀ j st i b rest, G b → (KL ts).drop i = .lparen :: (K 2 b ++ .rparen :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (K 2 b).length + 1) ∧
        WS st' = Item.apply W (WS st) (.callI b) ∧ KS st')
    (hcallL : ∀ j st i b bs rest, (∀ c ∈ b :: bs, G c) →
      (∀ c ∈ b :: bs, PlainHeadK (K 0 c)) →
      (KL ts).drop i = .lparen :: (argsKinds K b bs ++ .rparen :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (argsKinds K b bs).length + 1) ∧
        WS st' = Item.apply W (WS st) (.callL b bs) ∧ KS st') :
    ∀ (items : List (Item α)) (st : β) (i : Nat) (L : List Nat),
      (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r → ChainOkExt K p u items →
      (∀ it ∈ items, ∀ b ∈ it.trees, G b) → items.length < L.length → KS st →
      ∃ st', frun (forIn L st f) i = .ok (st', i + (items.flatMap (Item.kinds K)).length) ∧
        WS st' = items.foldl (Item.apply W) (WS st) ∧ KS st'
  | [], st, i, a :: L, h, _, _, _, hk => by
    refine ⟨st, ?_, rfl, hk⟩
    rw [frun_forIn_cons, hstop a st i (by simpa using h)]
    simp
  | .binI o b :: items, st, i, a :: L, h, ⟨h1, h2, h3, h4⟩, hg, hl, _ => by
    have hv : (KL ts).drop i = binTok o :: (K (binLvl o + 1) b ++
        (headTok K u items) :: ((items.flatMap (Item.kinds K) ++ u :: r).tail)) := by
      rw [h]
      cases items with
      | nil => simp [Item.kinds, headTok]
      | cons x xs =>
        obtain ⟨t, r', hx⟩ := item_kinds_cons K x
        have ht : headTok K u (x :: xs) = t := by simp only [headTok, hx, List.headD_cons]
        rw [ht]
        simp only [List.flatMap_cons, hx, Item.kinds.eq_1, List.cons_append, List.append_assoc,
          List.tail_cons]
    obtain ⟨st', hf, hw, hk'⟩ :=
      hbin a st i o b _ _ (hg (.binI o b) (by simp) b (by simp [Item.trees])) h1 h2 h3 hv
    have hd : (KL ts).drop (i + 1 + (K (binLvl o + 1) b).length) =
        items.flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := binTok o :: K (binLvl o + 1) b)
        (r := items.flatMap (Item.kinds K) ++ u :: r) (by rw [h]; simp [Item.kinds])
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    obtain ⟨st'', hr, hw', hk''⟩ :=
      items_loop_ext K W f WS KS G p u r hstop hbin hget hcall hcallL items
      st' _ L hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons]
    congr 2; omega
  | .getI x :: items, st, i, a :: L, h, ⟨⟨b, rest', hr⟩, h4⟩, hg, hl, _ => by
    subst hr
    have hv : (KL ts).drop i = .dot :: .ident x :: .lparen ::
        (K 2 b ++ .rparen :: (rest'.flatMap (Item.kinds K) ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw, hk'⟩ := hget a st i x _ hv
    have hd : (KL ts).drop (i + 2) =
        (Item.callI b :: rest').flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := [.dot, .ident x])
        (r := (Item.callI b :: rest').flatMap (Item.kinds K) ++ u :: r)
        (by rw [h]; simp [Item.kinds])
      simpa using this
    obtain ⟨st'', hr, hw', hk''⟩ :=
      items_loop_ext K W f WS KS G p u r hstop hbin hget hcall hcallL _ st'
      _ L hd h4 (fun it hit => hg it (by simp at hit ⊢; tauto)) (by simp at hl ⊢; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega
  | .callI b :: items, st, i, a :: L, h, h4, hg, hl, _ => by
    have hv : (KL ts).drop i =
        .lparen :: (K 2 b ++ .rparen :: (items.flatMap (Item.kinds K) ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw, hk'⟩ :=
      hcall a st i b _ (hg (.callI b) (by simp) b (by simp [Item.trees])) hv
    have hd : (KL ts).drop (i + 1 + (K 2 b).length + 1) =
        items.flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := .lparen :: (K 2 b ++ [.rparen]))
        (r := items.flatMap (Item.kinds K) ++ u :: r) (by rw [h]; simp [Item.kinds])
      simp at this
      rw [← this]; congr 1; omega
    obtain ⟨st'', hr, hw', hk''⟩ :=
      items_loop_ext K W f WS KS G p u r hstop hbin hget hcall hcallL items
      st' _ L hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega

  | .callL b bs :: items, st, i, a :: L, h, ⟨hpl, h4⟩, hg, hl, _ => by
    have hv : (KL ts).drop i = .lparen ::
        (argsKinds K b bs ++ .rparen :: (items.flatMap (Item.kinds K) ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw, hk'⟩ := hcallL a st i b bs _
      (fun c hc => hg (.callL b bs) (by simp) c (by simpa [Item.trees] using hc)) hpl hv
    have hd : (KL ts).drop (i + 1 + (argsKinds K b bs).length + 1) =
        items.flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := .lparen :: (argsKinds K b bs ++ [.rparen]))
        (r := items.flatMap (Item.kinds K) ++ u :: r) (by rw [h]; simp [Item.kinds])
      simp at this
      rw [← this]; congr 1; omega
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop_ext K W f WS KS G p u r hstop hbin hget hcall hcallL
      items st' _ L hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega


/-! ## The operator loop, operands at any kind, final stop `StopsExt` -/

theorem frun_exprTail_items_any_ext {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc)
    (hK2 : ∀ b, K 2 b = K 0 b)
    (hArg : ∀ {m i : Nat} {b : α} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = K 0 b ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1))
    (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      StopsExt p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOkExt K p u items) (hu : StopsExt p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) (hk : k = .plain ∨ k = .call) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call) := by
  have IHs : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b :=
    fun b hb c p' v rest i hp hd hs => IH b hb c p' v rest i hp hd (stopsExt_of_stops hs)
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = u :: r →
      frun (etBody ts (N + 1) p s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    rcases hu with (hm | ⟨q, bb, hq, hlt⟩) | hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
    · simp only [etBody, frun_bind, hpk, htok, hq, hlt, ↓reduceIte]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;>
      · simp only [etBody, frun_bind, hpk, htok]; rfl
  have hbin : ∀ j (st : St) i' o b v rest, G b → p ≤ binLvl o → isRot o = false →
      StopsExt (binLvl o + 1) v →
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
      (Or.inl (Or.inl (by simp)))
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
    obtain ⟨es, hes, hm⟩ := ExprTailKind.argSeq_of_any K W hK2 G N IHs b bs (i' + 1) rest hGs hPs
      (fdrop_succ hd)
    have hal := ArgListParse.argList_seq hes
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (argsKinds K b bs).length + 1)
    refine ⟨(mkI (.call st.1 es) sp, .call), ?_, ?_, Or.inr rfl⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
        hal, hsp]
      rfl
    · simp only [Item.apply, ← hm]
      rw [← relocInstrs_map]; rfl
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le K items
  obtain ⟨st', hl, hw, hk'⟩ := items_loop_ext K W (etBody ts (N + 1) p s)
    (fun st : St => relocInstr Loc.dummy st.1) (fun st : St => st.2 = .plain ∨ st.2 = .call)
    G p u r hstop hbin hget hcall hcallL items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG
    (by simp; omega) hk
  refine ⟨st'.1, st'.2, ?_, hw, hk'⟩
  rw [exprTail_eq, frun_bind, hl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt

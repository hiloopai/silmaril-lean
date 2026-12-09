module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockOperandParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoop
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: `exprTail` preserves the reported kind once it takes a step -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

/-- A loop-body program that never ends with `done`. -/
def Never (m : P (ForInStep St)) : Prop := ∀ i st j, frun m i ≠ .ok (.done st, j)

theorem never_bind {α : Type} {m : P α} {f : α → P (ForInStep St)} (h : ∀ a, Never (f a)) :
    Never (m >>= f) := by
  intro i st j
  rw [frun_bind]
  cases frun m i with
  | error e => simp
  | ok v => exact h v.1 v.2 st j

theorem never_map_yield {α : Type} {m : P α} {g : α → St} :
    Never ((fun a => ForInStep.yield (g a)) <$> m) := by
  intro i st j
  rw [frun_map]
  cases frun m i <;> simp

theorem never_pure_yield {z : St} : Never (pure (ForInStep.yield z)) := by
  intro i st j; simp [frun_pure]

theorem never_ite {c : Prop} [Decidable c] {a b : P (ForInStep St)} (ha : Never a)
    (hb : Never b) : Never (if c then a else b) := by
  split <;> assumption

/-- Close a `Never` goal by the program's structure. -/
macro "never_tac" : tactic =>
  `(tactic| repeat' (first
    | (apply never_bind; intro)
    | exact never_map_yield
    | exact never_pure_yield
    | apply never_ite
    | split))

/-- A `done` step of the loop body never moves the cursor. -/
theorem etBody_done_stay {ts : Array LToken} {n p s j i i' : Nat} {st st' : St}
    (h : frun (etBody ts n p s j st) i = .ok (.done st', i')) : i' = i ∧ st' = st := by
  obtain ⟨lt, hpk⟩ := frun_peekAt_any ts 0 i
  simp only [etBody, frun_bind, hpk] at h
  revert h
  split
  · split
    · simp only [frun_pure, Except.ok.injEq, Prod.mk.injEq, ForInStep.done.injEq]
      exact fun h => ⟨h.2.symm, h.1.symm⟩
    · intro h
      exact absurd h (by never_tac)
  · split <;> (try split) <;> first
      | (exfalso; contradiction)
      | (simp only [frun_pure, Except.ok.injEq, Prod.mk.injEq, ForInStep.done.injEq]
         exact fun h => ⟨h.2.symm, h.1.symm⟩)
      | (intro h; exact absurd h (by never_tac))

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse in
/-- The loop from `(x, k)`: either it stops at once, at the same cursor, returning `(x, k)`, or
its result does not depend on `k`. -/
theorem forIn_kind_stay (ts : Array LToken) (n p s : Nat) :
    ∀ (L : List Nat) (x : Instr Loc) (i : Nat),
    (∀ k, frun (forIn L (x, k) (etBody ts n p s)) i = .ok ((x, k), i)) ∨
    (∃ res, ∀ k, frun (forIn L (x, k) (etBody ts n p s)) i = res)
  | [], x, i => .inl fun k => rfl
  | a :: L, x, i => by
    have hk : ∀ k, frun (etBody ts n p s a (x, k)) i =
        (match frun (etBody ts n p s a (x, .plain)) i with
          | .ok (r, j) => .ok (adj k r, j)
          | .error e => .error e) := fun k => by
      rw [etBody_kind, frun_map]; cases frun (etBody ts n p s a (x, .plain)) i <;> rfl
    cases h : frun (etBody ts n p s a (x, .plain)) i with
    | error e =>
      exact .inr ⟨.error e, fun k => by rw [frun_forIn_cons, hk, h]⟩
    | ok v =>
      obtain ⟨r, j⟩ := v
      cases r with
      | done st =>
        obtain ⟨rfl, rfl⟩ := etBody_done_stay h
        exact .inl fun k => by rw [frun_forIn_cons, hk, h]; rfl
      | yield z =>
        exact .inr ⟨frun (forIn L z (etBody ts n p s)) j, fun k => by
          rw [frun_forIn_cons, hk, h]; rfl⟩

/-- **Once `exprTail` takes a step, its result, kind included, does not depend on the left
operand's kind.** Otherwise it returns its input, at the same cursor. -/
theorem exprTail_kind_step {ts : Array LToken} {n p s i j : Nat} {lhs y : Instr Loc}
    {k₀ k' : Kind} (h : frun (exprTail ts (n + 1) p false s lhs k₀) i = .ok ((y, k'), j))
    (k : Kind) :
    frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((y, k'), j) ∨
      (j = i ∧ y = lhs ∧ k' = k₀ ∧
        frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((lhs, k), i)) := by
  rw [exprTail_eq, frun_bind] at h ⊢
  rcases forIn_kind_stay ts n p s (List.range' 0 (ts.size + 1)) lhs i with hy | ⟨res, hr⟩
  · rw [hy k₀] at h; rw [hy k]
    have h' : (lhs, k₀) = (y, k') ∧ i = j := by simpa [frun_pure] using h
    obtain ⟨he, rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · rw [hr k₀] at h; rw [hr k]
    exact .inl h

/-! ## The operator loop with an any-kind operand hypothesis

A copy of `ExprLoop.argSeq_of` / `ExprLoop.frun_exprTail_items` whose operand hypothesis `IH` no
longer asks the operand's reported kind to be `.plain` or `.call`. The original proofs discard
that conjunct, so operands such as a bare block (`.block`) are admitted. -/

section AnyKind

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)

variable {α : Type}

/-- A comma-separated run of arguments, each parsed by `IH` at any reported kind, is an `ArgSeq`. -/
theorem argSeq_of_any {ts : Array LToken} (K : Nat → α → List Token) (W : α → Instr Loc)
    (hK2 : ∀ b, K 2 b = K 0 b) (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b) :
    ∀ (b : α) (bs : List α) (i : Nat) (rest : List Token),
      (∀ c ∈ b :: bs, G c) → (∀ c ∈ b :: bs, PlainHeadK (K 0 c)) →
      (KL ts).drop i = argsKinds K b bs ++ .rparen :: rest →
      ∃ es, ArgListParse.ArgSeq ts N i es (i + (argsKinds K b bs).length) ∧
        es.map (relocInstr Loc.dummy) = (b :: bs).map W
  | b, [], i, rest, hG, hP, h => by
    simp only [argsKinds, hK2] at h ⊢
    obtain ⟨t0, r0, h0, ht0, hr0⟩ := hP b (by simp)
    obtain ⟨x, k, hx, hw⟩ := IH b (hG b (by simp)) 0 0 .rparen rest i (by omega) h
      (Or.inl (by simp))
    refine ⟨[x], ⟨?_, ?_, ⟨k, by simpa using hx⟩, ⟨rest, fdrop_add h⟩⟩,
      by simp [hw]⟩
    · cases r0 with
      | nil => exact ⟨t0, .rparen, rest, by rw [h, h0]; rfl, ht0, by simp⟩
      | cons y ys =>
        exact ⟨t0, y, ys ++ .rparen :: rest, by rw [h, h0]; rfl, ht0, by simpa using hr0⟩
    · rw [h0]; simp
  | b, c :: cs, i, rest, hG, hP, h => by
    simp only [argsKinds, hK2, List.append_assoc, List.cons_append] at h ⊢
    obtain ⟨t0, r0, h0, ht0, hr0⟩ := hP b (by simp)
    obtain ⟨x, k, hx, hw⟩ := IH b (hG b (by simp)) 0 0 .comma _ i (by omega) h
      (Or.inl (by simp))
    have hq : (KL ts).drop (i + (K 0 b).length) = .comma ::
        (argsKinds K c cs ++ .rparen :: rest) := fdrop_add h
    obtain ⟨es, hes, hm⟩ := argSeq_of_any K W hK2 G N IH c cs (i + (K 0 b).length + 1) rest
      (fun d hd => hG d (by simp_all)) (fun d hd => hP d (by simp_all)) (fdrop_succ hq)
    refine ⟨x :: es, ?_, by simp [hw, hm]⟩
    obtain ⟨e1, es', rfl⟩ : ∃ e1 es', es = e1 :: es' := by
      cases es with
      | nil => cases cs <;> simp [ArgListParse.ArgSeq] at hes
      | cons e1 es' => exact ⟨e1, es', rfl⟩
    refine ⟨?_, i + (K 0 b).length, by rw [h0]; simp, ⟨k, by simpa using hx⟩, ⟨_, hq⟩,
      ?_⟩
    · cases r0 with
      | nil => exact ⟨t0, .comma, _, by rw [h, h0]; rfl, ht0, by simp⟩
      | cons y ys =>
        exact ⟨t0, y, _, by rw [h, h0]; rfl, ht0, by simpa using hr0⟩
    · have hlen : i + (K 0 b ++ Token.comma :: argsKinds K c cs).length =
          i + (K 0 b).length + 1 + (argsKinds K c cs).length := by simp; omega
      rw [hlen]; exact hes

/-! ## The operator loop, from a parse of every operand -/

theorem frun_exprTail_items_any {ts : Array LToken} (K : Nat → α → List Token)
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
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) (hk : k = .plain ∨ k = .call) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call) := by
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
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le K items
  obtain ⟨st', hl, hw, hk'⟩ := items_loop K W (etBody ts (N + 1) p s)
    (fun st : St => relocInstr Loc.dummy st.1) (fun st : St => st.2 = .plain ∨ st.2 = .call)
    G p u r hstop hbin hget hcall hcallL items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG
    (by simp; omega) hk
  refine ⟨st'.1, st'.2, ?_, hw, hk'⟩
  rw [exprTail_eq, frun_bind, hl]
  rfl

/-- `frun_exprTail_items_any` at **any** left-operand kind `k`: the reported kind is `.plain` or
`.call`, or `k` itself when the tail takes no step. -/
theorem frun_exprTail_items_anyk {ts : Array LToken} (K : Nat → α → List Token)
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
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call ∨ k' = k) := by
  obtain ⟨x, k', hrun, hw, hk'⟩ := frun_exprTail_items_any K W hK2 hArg G N IH p s lhs .plain
    items u r i h hc hu hG (Or.inl rfl)
  rcases exprTail_kind_step hrun k with h1 | ⟨hj, rfl, -, h2⟩
  · exact ⟨x, k', h1, hw, hk'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩
  · refine ⟨x, k, ?_, hw, Or.inr (Or.inr rfl)⟩
    rw [h2, hj]

end AnyKind

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production precedence climbing on rendered operator trees

A tree printed at level `p` splits into a primary followed by tail items (`split`, `kinds_split`,
`wax_split`):

* the primary is a parameter, or a subtree that is parenthesized at its level;
* each tail item is an infix operator with its right operand, `.rotl` / `.rotr`, or a call
  argument list.

The production `exprTail` loop body is stated as `etBody` (`exprTail_eq` is `rfl`).
`items_loop` steps it through any item list that satisfies `ChainOk`:

* each right operand is followed by a token that stops it at its level;
* `.name` is followed by `(`.

`chain_split` proves that every split satisfies `ChainOk`. `frun_expr_tree` is a strong induction
on tree size with explicit fuel.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)

/-- Tail items of a printed expression. -/
inductive Item where
  | binI (o : Silmaril.Wasm.IntBinOp) (b : OpTree)
  | getI (x : String)
  | callI (b : OpTree)

def Item.kinds : Item → List Token
  | .binI o b => binTok o :: b.kinds (binLvl o + 1)
  | .getI x => [.dot, .ident x]
  | .callI b => .lparen :: (b.kinds 2 ++ [.rparen])

def Item.apply (w : Instr Loc) : Item → Instr Loc
  | .binI o b => binBody o w b.wax
  | .getI x => Convert.mk (.structGet w (Convert.ident x))
  | .callI b => Convert.mk (.call w [b.wax])

/-- Split a tree printed at `p` into a primary (printed at the returned level) and tail items. -/
def split : Nat → OpTree → OpTree × Nat × List Item
  | p, .param k => (.param k, p, [])
  | p, .bin o a b =>
    if binLvl o < p then (.bin o a b, p, []) else
    let r := split (binLvl o) a
    (r.1, r.2.1, r.2.2 ++ (if isRot o then [.getI (rotName o), .callI b] else [.binI o b]))

theorem kinds_split : ∀ (p : Nat) (e : OpTree),
    e.kinds p = (split p e).1.kinds (split p e).2.1 ++ (split p e).2.2.flatMap Item.kinds
  | p, .param k => by simp [split, OpTree.kinds]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      rw [OpTree.kinds]
      have ih := kinds_split (binLvl o) a
      cases o <;> simp_all [isRot, binLvl, Item.kinds]


theorem wax_split : ∀ (p : Nat) (e : OpTree),
    e.wax = (split p e).2.2.foldl Item.apply (split p e).1.wax
  | p, .param k => rfl
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false, List.foldl_append]
      rw [← wax_split (binLvl o) a]
      cases o <;> rfl

def headTok (u : Token) : List Item → Token
  | [] => u
  | it :: _ => it.kinds.headD u

/-- What the operator loop needs of an item list, ending at `u`. -/
def ChainOk (p : Nat) (u : Token) : List Item → Prop
  | [] => True
  | .binI o _ :: rest => p ≤ binLvl o ∧ isRot o = false ∧ Stops (binLvl o + 1) (headTok u rest) ∧
      ChainOk p u rest
  | .getI _ :: rest => (∃ b rest', rest = .callI b :: rest') ∧ ChainOk p u rest
  | .callI _ :: rest => ChainOk p u rest

theorem item_kinds_cons (it : Item) : ∃ t r, it.kinds = t :: r := by
  cases it <;> exact ⟨_, _, rfl⟩

theorem headTok_cons (u v : Token) (it : Item) (xs : List Item) :
    headTok u (it :: xs) = headTok v (it :: xs) := by
  obtain ⟨t, r, h⟩ := item_kinds_cons it
  simp [headTok, h]

theorem chainOk_append (p : Nat) (u : Token) : ∀ (xs ys : List Item),
    ChainOk p (headTok u ys) xs → ChainOk p u ys → ChainOk p u (xs ++ ys)
  | [], ys, _, h => h
  | .binI o b :: xs, ys, ⟨h1, h2, h3, h4⟩, hy => by
    refine ⟨h1, h2, ?_, chainOk_append p u xs ys h4 hy⟩
    cases xs with
    | nil => simpa [headTok] using h3
    | cons x xs =>
      obtain ⟨t, r, hx⟩ := item_kinds_cons x
      have e : (x :: xs).append ys = x :: (xs ++ ys) := rfl
      simp only [e, headTok, hx, List.headD_cons] at h3 ⊢
      exact h3
  | .getI x :: xs, ys, ⟨⟨b, r, hr⟩, h4⟩, hy => by
    refine ⟨⟨b, r ++ ys, by simp [hr]⟩, chainOk_append p u xs ys h4 hy⟩
  | .callI b :: xs, ys, h, hy => chainOk_append p u xs ys h hy


def StopsAbove (p : Nat) (u : Token) : Prop := ∀ l, p ≤ l → l ≤ 10 → Stops (l + 1) u

theorem chainOk_mono {p q : Nat} (hpq : p ≤ q) (u : Token) :
    ∀ xs : List Item, ChainOk q u xs → ChainOk p u xs
  | [], _ => trivial
  | .binI o b :: xs, ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, chainOk_mono hpq u xs h4⟩
  | .getI x :: xs, ⟨h1, h4⟩ => ⟨h1, chainOk_mono hpq u xs h4⟩
  | .callI b :: xs, h => chainOk_mono hpq u xs h

theorem binLvl_le (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) : binLvl o ≤ 10 := by
  cases o <;> simp_all [isRot, binLvl]

theorem stopsAbove_binTok (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) :
    StopsAbove (binLvl o) (binTok o) := by
  intro l hl _
  refine Or.inr ?_
  cases o <;> (rename_i s; cases s) <;> simp_all [isRot, binTok, binLvl, binOpOf?] <;> omega

theorem chain_split : ∀ (p : Nat) (e : OpTree) (u : Token), StopsAbove p u →
    ChainOk p u (split p e).2.2
  | p, .param k, u, _ => trivial
  | p, .bin o a b, u, hu => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, ChainOk]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine chainOk_append p u _ _ ?_ ?_
        · exact chainOk_mono (by omega) _ _
            (chain_split (binLvl o) a _ (stopsAbove_binTok o hr))
        · exact ⟨by omega, hr, hu (binLvl o) (by omega) (binLvl_le o hr), trivial⟩
      | true =>
        simp only [ite_true]
        refine chainOk_append p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        rw [h13]
        exact chainOk_mono (by omega) _ _ (chain_split 13 a _ (fun l hl hl' => by omega))


def Item.tree : Item → Option OpTree
  | .binI _ b => some b
  | .getI _ => none
  | .callI b => some b

theorem items_loop {β : Type} {ts : Array LToken} (f : Nat → β → P (ForInStep β))
    (W : β → Instr Loc) (G : OpTree → Prop) (p : Nat) (u : Token) (r : List Token)
    (hstop : ∀ j st i, (KL ts).drop i = u :: r → frun (f j st) i = .ok (.done st, i))
    (hbin : ∀ j st i o b v rest, G b → p ≤ binLvl o → isRot o = false → Stops (binLvl o + 1) v →
      (KL ts).drop i = binTok o :: (b.kinds (binLvl o + 1) ++ v :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (b.kinds (binLvl o + 1)).length) ∧
        W st' = Item.apply (W st) (.binI o b))
    (hget : ∀ j st i x rest, (KL ts).drop i = .dot :: .ident x :: .lparen :: rest →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 2) ∧ W st' = Item.apply (W st) (.getI x))
    (hcall : ∀ j st i b rest, G b → (KL ts).drop i = .lparen :: (b.kinds 2 ++ .rparen :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (b.kinds 2).length + 1) ∧
        W st' = Item.apply (W st) (.callI b)) :
    ∀ (items : List Item) (st : β) (i : Nat) (L : List Nat),
      (KL ts).drop i = items.flatMap Item.kinds ++ u :: r → ChainOk p u items →
      (∀ it ∈ items, ∀ b, it.tree = some b → G b) → items.length < L.length →
      ∃ st', frun (forIn L st f) i = .ok (st', i + (items.flatMap Item.kinds).length) ∧
        W st' = items.foldl Item.apply (W st)
  | [], st, i, a :: L, h, _, _, _ => by
    refine ⟨st, ?_, rfl⟩
    rw [frun_forIn_cons, hstop a st i (by simpa using h)]
    simp
  | .binI o b :: items, st, i, a :: L, h, ⟨h1, h2, h3, h4⟩, hg, hl => by
    have hv : (KL ts).drop i = binTok o :: (b.kinds (binLvl o + 1) ++
        (headTok u items) :: ((items.flatMap Item.kinds ++ u :: r).tail)) := by
      rw [h]
      cases items with
      | nil => simp [Item.kinds, headTok]
      | cons x xs =>
        obtain ⟨t, r', hx⟩ := item_kinds_cons x
        have ht : headTok u (x :: xs) = t := by simp only [headTok, hx, List.headD_cons]
        rw [ht]
        simp only [List.flatMap_cons, hx, Item.kinds.eq_1, List.cons_append, List.append_assoc, List.tail_cons]
    obtain ⟨st', hf, hw⟩ := hbin a st i o b _ _ (hg (.binI o b) (by simp) b rfl) h1 h2 h3 hv
    have hd : (KL ts).drop (i + 1 + (b.kinds (binLvl o + 1)).length) =
        items.flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := binTok o :: b.kinds (binLvl o + 1)) (r := items.flatMap Item.kinds ++ u :: r)
        (by rw [h]; simp [Item.kinds])
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    obtain ⟨st'', hr, hw'⟩ := items_loop f W G p u r hstop hbin hget hcall items st' _ L hd h4
      (fun it hit => hg it (by simp [hit])) (by simp at hl; omega)
    refine ⟨st'', ?_, by rw [hw', hw]; rfl⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons]
    congr 2; omega
  | .getI x :: items, st, i, a :: L, h, ⟨⟨b, rest', hr⟩, h4⟩, hg, hl => by
    subst hr
    have hv : (KL ts).drop i = .dot :: .ident x :: .lparen ::
        (b.kinds 2 ++ .rparen :: (rest'.flatMap Item.kinds ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw⟩ := hget a st i x _ hv
    have hd : (KL ts).drop (i + 2) = (Item.callI b :: rest').flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := [.dot, .ident x]) (r := (Item.callI b :: rest').flatMap Item.kinds ++ u :: r)
        (by rw [h]; simp [Item.kinds])
      simpa using this
    obtain ⟨st'', hr, hw'⟩ := items_loop f W G p u r hstop hbin hget hcall _ st' _ L hd h4
      (fun it hit => hg it (by simp at hit ⊢; tauto)) (by simp at hl ⊢; omega)
    refine ⟨st'', ?_, by rw [hw', hw]; rfl⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega
  | .callI b :: items, st, i, a :: L, h, h4, hg, hl => by
    have hv : (KL ts).drop i = .lparen :: (b.kinds 2 ++ .rparen :: (items.flatMap Item.kinds ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw⟩ := hcall a st i b _ (hg (.callI b) (by simp) b rfl) hv
    have hd : (KL ts).drop (i + 1 + (b.kinds 2).length + 1) = items.flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := .lparen :: (b.kinds 2 ++ [.rparen])) (r := items.flatMap Item.kinds ++ u :: r)
        (by rw [h]; simp [Item.kinds])
      simp at this
      rw [← this]; congr 1; omega
    obtain ⟨st'', hr, hw'⟩ := items_loop f W G p u r hstop hbin hget hcall items st' _ L hd h4
      (fun it hit => hg it (by simp [hit])) (by simp at hl; omega)
    refine ⟨st'', ?_, by rw [hw', hw]; rfl⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega


theorem items_length_le : ∀ items : List Item, items.length ≤ (items.flatMap Item.kinds).length
  | [] => by simp
  | it :: items => by
    have := items_length_le items
    obtain ⟨t, r, h⟩ := item_kinds_cons it
    simp only [List.flatMap_cons, List.length_append, h, List.length_cons]; omega

abbrev St := Instr Loc × Kind

theorem loop_form {ts : Array LToken} (f : Nat → St → P (ForInStep St)) (G : OpTree → Prop)
    (p : Nat) (u : Token) (r : List Token)
    (hstop : ∀ j st i, (KL ts).drop i = u :: r → frun (f j st) i = .ok (.done st, i))
    (hbin : ∀ j (st : St) i o b v rest, G b → p ≤ binLvl o → isRot o = false →
      Stops (binLvl o + 1) v →
      (KL ts).drop i = binTok o :: (b.kinds (binLvl o + 1) ++ v :: rest) →
      ∃ st' : St, frun (f j st) i = .ok (.yield st', i + 1 + (b.kinds (binLvl o + 1)).length) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.binI o b))
    (hget : ∀ j (st : St) i x rest, (KL ts).drop i = .dot :: .ident x :: .lparen :: rest →
      ∃ st' : St, frun (f j st) i = .ok (.yield st', i + 2) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.getI x))
    (hcall : ∀ j (st : St) i b rest, G b →
      (KL ts).drop i = .lparen :: (b.kinds 2 ++ .rparen :: rest) →
      ∃ st' : St, frun (f j st) i = .ok (.yield st', i + 1 + (b.kinds 2).length + 1) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.callI b))
    (items : List Item) (lhs : Instr Loc) (k : Kind) (i : Nat)
    (h : (KL ts).drop i = items.flatMap Item.kinds ++ u :: r) (hc : ChainOk p u items)
    (hG : ∀ it ∈ items, ∀ b, it.tree = some b → G b) :
    ∃ x k', (match frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) f) i with
        | .ok (a, j) => frun (pure (a.1, a.2) : P St) j
        | .error e => .error e) = .ok ((x, k'), i + (items.flatMap Item.kinds).length) ∧
      relocInstr Loc.dummy x = items.foldl Item.apply (relocInstr Loc.dummy lhs) := by
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le items
  obtain ⟨st', hl, hw⟩ := items_loop f (fun st : St => relocInstr Loc.dummy st.1) G p u r
    hstop hbin hget hcall items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG (by simp; omega)
  exact ⟨st'.1, st'.2, by rw [hl]; rfl, hw⟩


/-- The infix operator of a non-rotation. -/
def bop : Silmaril.Wasm.IntBinOp → BinOp
  | .add => .add | .sub => .sub | .mul => .mul
  | .div s => .div (some (Convert.signage s)) | .rem s => .rem (Convert.signage s)
  | .and => .and | .or => .or | .xor => .xor | .shl => .shl
  | .shr s => .shr (Convert.signage s)
  | .rotl | .rotr => .add

theorem binOpOf_binTok (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) :
    binOpOf? (binTok o) = some (binLvl o, bop o) := by
  cases o <;> (try rename_i s; cases s) <;> simp_all [isRot] <;> rfl

theorem binBody_nonrot (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) (a c : Instr Loc) :
    binBody o a c = Convert.mk (.binOp (Convert.L (bop o)) a c) := by
  cases o <;> (try rename_i s; cases s) <;> simp_all [isRot] <;> rfl

theorem binLvl_ne4 (o : Silmaril.Wasm.IntBinOp) : (binLvl o == 4) = false := by
  cases o <;> rfl

theorem kinds_two : ∀ b : OpTree, b.kinds 2 = b.kinds 0
  | .param _ => rfl
  | .bin o a b => by
    have h1 : ¬ binLvl o < 2 := by cases o <;> simp [binLvl]
    simp [OpTree.kinds, h1]

theorem colon_not_mem : ∀ (p : Nat) (b : OpTree), Token.colon ∉ b.kinds p
  | _, .param _ => by simp [OpTree.kinds]
  | p, .bin o a b => by
    have ha := colon_not_mem 13 a
    have ha' := colon_not_mem (binLvl o) a
    have hb := colon_not_mem 2 b
    have hb' := colon_not_mem (binLvl o + 1) b
    have ht : Token.colon ≠ binTok o := by cases o <;> (try rename_i s; cases s) <;> simp [binTok]
    unfold OpTree.kinds
    split <;> split <;> simp_all

theorem kinds_head : ∀ (p : Nat) (b : OpTree), (b.kinds p).head? = some .lparen ∨
    ∃ k, (b.kinds p).head? = some (.ident (Convert.localName k))
  | _, .param k => Or.inr ⟨k.val, rfl⟩
  | p, .bin o a b => by
    by_cases h1 : binLvl o < p
    · left; simp [OpTree.kinds, h1]
    · cases hr : isRot o with
      | true =>
        rcases kinds_head 13 a with h | ⟨k, h⟩
        · left; simp [OpTree.kinds, h1, hr, List.head?_append, h]
        · right; exact ⟨k, by simp [OpTree.kinds, h1, hr, List.head?_append, h]⟩
      | false =>
        rcases kinds_head (binLvl o) a with h | ⟨k, h⟩
        · left; simp [OpTree.kinds, h1, hr, List.head?_append, h]
        · right; exact ⟨k, by simp [OpTree.kinds, h1, hr, List.head?_append, h]⟩


theorem frun_argList_one {ts : Array LToken} {m i : Nat} {b : OpTree} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = b.kinds 0 ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (b.kinds 0).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (b.kinds 0).length + 1) := by
  obtain ⟨t0, r0, h0⟩ : ∃ t0 r0, b.kinds 0 = t0 :: r0 := by
    rcases kinds_head 0 b with h | ⟨_, h⟩ <;>
    · cases hk : b.kinds 0 with
      | nil => simp [hk] at h
      | cons t r => exact ⟨t, r, rfl⟩
  have hd0 : (KL ts).drop i = t0 :: (r0 ++ .rparen :: rest) := by rw [hd, h0]; rfl
  have hne : t0 ≠ .rparen := by
    rcases kinds_head 0 b with h | ⟨_, h⟩ <;> simp [h0] at h <;> simp [h]
  have hc : (KL ts).drop (i + (b.kinds 0).length) = .rparen :: rest := fdrop_add hd
  obtain ⟨_, hex⟩ := frun_expect (w := "',' or ')'") hc
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  have hnc : (t0 == Token.rparen) = false := by simpa using hne
  obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, r0 ++ .rparen :: rest = t1 :: r1 := by
    cases r0 with
    | nil => exact ⟨_, _, rfl⟩
    | cons t r => exact ⟨_, _, rfl⟩
  have hd1 : (KL ts).drop i = t0 :: t1 :: r1 := by rw [hd0, h1]
  have ht1 : t1 ≠ .colon := by
    intro hc'
    cases r0 with
    | nil => simp at h1; rw [← h1.1] at hc'; cases hc'
    | cons t r =>
      simp at h1
      have hcm : Token.colon ∈ b.kinds 0 := by rw [h0]; simp [h1.1, hc']
      exact colon_not_mem 0 b hcm
  simp only [argList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs, range_cons,
    frun_forIn_cons, frun_peek hd0, hnc, Bool.false_eq_true, ↓reduceIte, hs0, frun_peek2 hd1]
  have hacc := frun_accept_no (u := .comma) hc (by simp)
  rcases kinds_head 0 b with hk | ⟨kk, hk⟩ <;> simp only [h0, List.head?_cons, Option.some.injEq] at hk <;>
    subst hk
  · simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]
    rfl
  · cases t1 <;> first
      | exact absurd rfl ht1
      | (simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]; rfl)


/-- The loop body of `exprTail` at minimum level `p` (not under a dispatch index), as elaborated. -/
def etBody (ts : Array LToken) (n p s : Nat) : Nat → St → P (ForInStep St) :=
  fun _ st => do
    let t ← peekAt ts 0
    match binOpOf? t.tok with
      | some (lvl, op) =>
        if lvl < p then pure (ForInStep.done (st.1, st.2))
        else do
          let _ ← advance ts
          let y1 ← expr ts (n) (lvl + 1) false
          let dl ← spanFrom ts s
          if (lvl == 4) = true then do
              let dl1 ← peek ts
              match binOpOf? dl1 with
                | some (4, _) => do
                  failHere ts "Comparison operators are not associative; add parentheses."
                  pure
                      (ForInStep.yield
                        (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl,
                          Kind.plain))
                | _ =>
                  pure
                    (ForInStep.yield
                      (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl, Kind.plain))
            else
              pure
                (ForInStep.yield
                  (mkI (InstrDesc.binOp { desc := op, loc := t.loc } st.1 y1.1) dl, Kind.plain))
      | none =>
        match t.tok with
        | Token.questionmark =>
          if 3 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let y1 ← expr ts (n) 0 false
            let _ ← expect ts Token.colon "':'"
            let y2 ← expr ts (n) 3 false
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.select st.1 y1.1 y2.1) dl, Kind.plain))
        | Token.as =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let dl ← peek ts
            match dl with
              | Token.questionmark => do
                let nullable ← accept ts Token.questionmark
                let d ← descOperand ts (n)
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.castDesc st.1 nullable d) dl, Kind.plain))
              | Token.descriptor => do
                let nullable ← accept ts Token.questionmark
                let d ← descOperand ts (n)
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.castDesc st.1 nullable d) dl, Kind.plain))
              | _ => do
                let ct ← castType ts
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.cast st.1 ct) dl, Kind.plain))
        | Token.is =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let rt ← refType ts
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.test st.1 rt) dl, Kind.plain))
        | Token.on_ =>
          if 11 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let _ ← expect ts Token.lbracket "'['"
            let hs ← bracketList ts (onClause ts) Token.rbracket
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.on st.1 hs) dl, Kind.plain))
        | Token.bang =>
          if 13 < p then pure (ForInStep.done (st.1, st.2))
          else do
            let _ ← advance ts
            let dl ← spanFrom ts s
            pure (ForInStep.yield (mkI (InstrDesc.nonNull st.1) dl, Kind.plain))
        | Token.dot => do
          let _ ← advance ts
          let dl ← accept ts Token.descriptor
          if dl = true then do
              let dl ← spanFrom ts s
              pure (ForInStep.yield (mkI (InstrDesc.getDescriptor st.1) dl, Kind.plain))
            else do
              let x ← ident ts
              let dl ← accept ts Token.equal
              if dl = true then do
                  let y1 ← expr ts (n) 2 false
                  let dl ← spanFrom ts s
                  pure (ForInStep.yield (mkI (InstrDesc.structSet st.1 x y1.1) dl, Kind.plain))
                else do
                  let dl ← spanFrom ts s
                  pure (ForInStep.yield (mkI (InstrDesc.structGet st.1 x) dl, Kind.plain))
        | Token.lparen => do
          let _ ← advance ts
          let args ← argList ts (n)
          let dl ← spanFrom ts s
          pure (ForInStep.yield (mkI (InstrDesc.call st.1 args) dl, Kind.call))
        | Token.lbracket =>
          if false = true then do
            let t2 ← peek2 ts
            if (t2 == Token.quote || t2 == Token.else_) = true then pure (ForInStep.done (st.1, st.2))
              else do
                let _ ← advance ts
                let y1 ← expr ts (n) 0 false
                let _ ← expect ts Token.rbracket "']'"
                let dl ← accept ts Token.equal
                if dl = true then do
                    let y2 ← expr ts (n) 2 false
                    let dl ← spanFrom ts s
                    pure
                        (ForInStep.yield (mkI (InstrDesc.arraySet st.1 y1.1 y2.1) dl, Kind.plain))
                  else do
                    let dl ← spanFrom ts s
                    pure (ForInStep.yield (mkI (InstrDesc.arrayGet st.1 y1.1) dl, Kind.plain))
          else do
            let _ ← advance ts
            let y1 ← expr ts (n) 0 false
            let _ ← expect ts Token.rbracket "']'"
            let dl ← accept ts Token.equal
            if dl = true then do
                let y2 ← expr ts (n) 2 false
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.arraySet st.1 y1.1 y2.1) dl, Kind.plain))
              else do
                let dl ← spanFrom ts s
                pure (ForInStep.yield (mkI (InstrDesc.arrayGet st.1 y1.1) dl, Kind.plain))
        | _ => pure (ForInStep.done (st.1, st.2))

theorem exprTail_eq (ts : Array LToken) (n p s : Nat) (lhs : Instr Loc) (k : Kind) :
    exprTail ts (n + 1) p false s lhs k =
      (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n p s) >>= fun a => pure (a.1, a.2)) := by
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  simp only [exprTail, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rfl

theorem frun_exprTail_items {ts : Array LToken} (G : OpTree → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, (KL ts).drop i = b.kinds p' ++ v :: rest → Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (b.kinds p').length) ∧
        relocInstr Loc.dummy x = b.wax)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List Item) (u : Token) (r : List Token)
    (i : Nat) (h : (KL ts).drop i = items.flatMap Item.kinds ++ u :: r)
    (hc : ChainOk p u items) (hu : Stops p u) (hG : ∀ it ∈ items, ∀ b, it.tree = some b → G b) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap Item.kinds).length) ∧
      relocInstr Loc.dummy x = items.foldl Item.apply (relocInstr Loc.dummy lhs) := by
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
      (KL ts).drop i' = binTok o :: (b.kinds (binLvl o + 1) ++ v :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (b.kinds (binLvl o + 1)).length) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.binI o b) := by
    intro j st i' o b v rest hGb hp hr hs hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    obtain ⟨x, kx, hx, hw⟩ := IH b hGb 1 (binLvl o + 1) v rest (i' + 1) (fdrop_succ hd) hs
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (b.kinds (binLvl o + 1)).length)
    refine ⟨(mkI (.binOp ⟨bop o, lt.loc⟩ st.1 x) sp, .plain), ?_, ?_⟩
    · have hnl : ¬ binLvl o < p := by omega
      simp only [etBody, frun_bind, hpk, htok, binOpOf_binTok o hr, hnl, ↓reduceIte, ha, hx, hsp,
        binLvl_ne4, Bool.false_eq_true]
      rfl
    · rw [Item.apply, binBody_nonrot o hr, ← hw]; rfl
  have hget : ∀ j (st : St) i' x rest, (KL ts).drop i' = .dot :: .ident x :: .lparen :: rest →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' = .ok (.yield st', i' + 2) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.getI x) := by
    intro j st i' x rest hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    have h1 := fdrop_succ hd
    obtain ⟨lx, hi⟩ := frun_ident h1
    have h2 := fdrop_succ h1
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + 1)
    refine ⟨(mkI (.structGet st.1 ⟨x, lx⟩) sp, .plain), ?_, rfl⟩
    simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.dot = none from rfl, ha,
      frun_accept_no (u := .descriptor) h1 (by simp),
      Bool.false_eq_true, ↓reduceIte, hi, frun_accept_no (u := .equal) h2 (by simp), hsp]
    rfl
  have hcall : ∀ j (st : St) i' b rest, G b →
      (KL ts).drop i' = .lparen :: (b.kinds 2 ++ .rparen :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (b.kinds 2).length + 1) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.callI b) := by
    intro j st i' b rest hGb hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    have h1 : (KL ts).drop (i' + 1) = b.kinds 0 ++ .rparen :: rest := by
      rw [fdrop_succ hd, kinds_two]
    obtain ⟨x, kx, hx, hw⟩ := IH b hGb 0 0 .rparen rest (i' + 1) h1 (Or.inl (by simp))
    have hal := frun_argList_one (m := N) h1 (by simpa using hx)
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (b.kinds 0).length + 1)
    refine ⟨(mkI (.call st.1 [x]) sp, .call), ?_, ?_⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha, hal,
        hsp, kinds_two]
      rfl
    · simp only [Item.apply]; rw [← hw]; rfl
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le items
  obtain ⟨st', hl, hw⟩ := items_loop (etBody ts (N + 1) p s) (fun st : St => relocInstr Loc.dummy st.1)
    G p u r hstop hbin hget hcall items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG
    (by simp; omega)
  refine ⟨st'.1, st'.2, ?_, hw⟩
  rw [exprTail_eq, frun_bind, hl]
  rfl


theorem stopsAbove_of (p : Nat) (u : Token) (h : Stops p u) : StopsAbove p u := by
  intro l hl _
  rcases h with h | ⟨q, b, hq, hlt⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, b, hq, by omega⟩

theorem split_prim : ∀ (p : Nat) (e : OpTree),
    (∃ k, (split p e).1 = .param k) ∨
      (∃ o a b, (split p e).1 = .bin o a b ∧ binLvl o < (split p e).2.1)
  | p, .param k => Or.inl ⟨k, rfl⟩
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp only [h, ite_true]; exact Or.inr ⟨o, a, b, rfl, h⟩
    · simp only [h, ite_false]; exact split_prim _ a

theorem split_size : ∀ (p : Nat) (e : OpTree), (split p e).1.size ≤ e.size
  | p, .param k => le_refl _
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      have := split_size (binLvl o) a
      simp [OpTree.size]; omega

theorem split_size_lt (p : Nat) (o : Silmaril.Wasm.IntBinOp) (a b : OpTree)
    (h : ¬ binLvl o < p) : (split p (.bin o a b)).1.size < (OpTree.bin o a b).size := by
  unfold split
  simp only [h, ite_false]
  have := split_size (binLvl o) a
  simp [OpTree.size]; omega

theorem split_items_size : ∀ (p : Nat) (e : OpTree), ∀ it ∈ (split p e).2.2, ∀ b,
    it.tree = some b → b.size < e.size
  | p, .param k => by simp [split]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      rw [List.mem_append] at hit
      rcases hit with hit | hit
      · have := split_items_size _ a it hit c hc
        simp [OpTree.size]; omega
      · split at hit <;> simp at hit <;> rcases hit with rfl | rfl <;> simp_all [Item.tree, OpTree.size] <;>
          omega

/-- Tokens after which an identifier is a plain variable reference. -/
def IdentEnd (v : Token) : Prop := v ≠ .coloncolon ∧ v ≠ .colonequal ∧ v ≠ .sharp

theorem identEnd_head (p : Nat) (u : Token) (hu : Stops p u) :
    ∀ items : List Item, IdentEnd (headTok u items)
  | [] => by
    rcases hu with h | ⟨q, b, hq, _⟩
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [IdentEnd, headTok]
    · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [binOpOf?] at hq)
  | .binI o b :: _ => by
    simp only [headTok, Item.kinds, List.headD_cons]
    cases o <;> (rename_i s; cases s) <;> simp [IdentEnd, binTok]
  | .getI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]
  | .callI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]

theorem frun_operand_param {ts : Array LToken} {i n : Nat} {x : String} {v : Token}
    {rest : List Token} (h : (KL ts).drop i = .ident x :: v :: rest) (hv : IdentEnd v) :
    ∃ l, frun (operand ts (n + 1)) i = .ok ((mkI (.get ⟨x, l⟩) l, .plain), i + 1) := by
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨l, hi⟩ := frun_ident h
  have h1 := fdrop_succ h
  refine ⟨l, ?_⟩
  obtain ⟨h1', h2', h3'⟩ := hv
  simp only [operand, frun_bind, hs0, hpk, htok, hi, frun_peek h1]
  cases v <;> first
    | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h3' | rfl

theorem frun_operand_paren {ts : Array LToken} {i n : Nat} {e : OpTree} {rest : List Token}
    {x : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .lparen :: (e.kinds 0 ++ .rparen :: rest))
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((x, k), i + 1 + (e.kinds 0).length)) :
    frun (operand ts (n + 1)) i = .ok ((x, .plain), i + 1 + (e.kinds 0).length + 1) := by
  obtain ⟨s0, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨s1, hs1⟩ := frun_startPos ts (i + 1)
  have hc : (KL ts).drop (i + 1 + (e.kinds 0).length) = .rparen :: rest := fdrop_add (fdrop_succ h)
  obtain ⟨_, ha2, _⟩ := frun_advance hc
  simp only [operand, frun_bind, hs0, hpk, htok, ha, hs1, he, frun_peek hc, ha2]
  rfl


theorem size_pos : ∀ e : OpTree, 1 ≤ e.size
  | .param _ => le_refl _
  | .bin _ a b => by simp [OpTree.size]

theorem kinds_paren (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) (q : Nat) (h : binLvl o < q) :
    (OpTree.bin o a b).kinds q = .lparen :: ((OpTree.bin o a b).kinds 0 ++ [.rparen]) := by
  have h0 : ¬ binLvl o < 0 := by omega
  simp only [OpTree.kinds, h, h0, ite_true, ite_false]

theorem frun_expr_unfold {ts : Array LToken} (N p i : Nat) :
    frun (expr ts (N + 1) p false) i = frun (do
      let s ← startPos ts
      let (lhs, k) ← operand ts N
      exprTail ts N p false s lhs k) i := rfl

theorem frun_expr_tree {ts : Array LToken} : ∀ (m : Nat) (e : OpTree), e.size ≤ m →
    ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat),
      (KL ts).drop i = e.kinds p ++ u :: r → Stops p u →
      ∃ x k, frun (expr ts (n + 16 * m + 16) p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
        relocInstr Loc.dummy x = e.wax
  | 0, e, hs, _, _, _, _, _, _, _ => absurd hs (by have := size_pos e; omega)
  | m + 1, e, hs, n, p, u, r, i, h, hu => by
    have IH := frun_expr_tree (ts := ts) m
    -- the unparenthesized case, at any level where `e` needs no parentheses
    have U : ∀ n' p' u' r' i', (KL ts).drop i' = e.kinds p' ++ u' :: r' → Stops p' u' →
        (∀ o a b, e = .bin o a b → ¬ binLvl o < p') →
        ∃ x k, frun (expr ts (n' + 16 * (m + 1) + 8) p' false) i' =
            .ok ((x, k), i' + (e.kinds p').length) ∧ relocInstr Loc.dummy x = e.wax := by
      intro n' p' u' r' i' h' hu' hnp
      have hk := kinds_split p' e
      have hw := wax_split p' e
      have hch := chain_split p' e u' (stopsAbove_of p' u' hu')
      have hG : ∀ it ∈ (split p' e).2.2, ∀ b, it.tree = some b → b.size ≤ m := by
        intro it hit b hb
        have := split_items_size p' e it hit b hb
        omega
      have hd : (KL ts).drop i' = (split p' e).1.kinds (split p' e).2.1 ++
          ((split p' e).2.2.flatMap Item.kinds ++ u' :: r') := by rw [h', hk]; simp
      obtain ⟨s0, hs0⟩ := frun_startPos ts i'
      have hfuel : n' + 16 * (m + 1) + 8 = (n' + 16 * m + 22) + 1 + 1 := by omega
      have hIH : ∀ b : OpTree, b.size ≤ m → ∀ c p'' v rest j, (KL ts).drop j = b.kinds p'' ++ v :: rest →
          Stops p'' v → ∃ x k, frun (expr ts (n' + 16 * m + 21 + c) p'' false) j =
            .ok ((x, k), j + (b.kinds p'').length) ∧ relocInstr Loc.dummy x = b.wax := by
        intro b hb c p'' v rest j hj hv
        have := IH b hb (n' + 5 + c) p'' v rest j hj hv
        rwa [show n' + 5 + c + 16 * m + 16 = n' + 16 * m + 21 + c by omega] at this
      -- the primary
      obtain ⟨lhs, hop, hlw⟩ : ∃ lhs, frun (operand ts (n' + 16 * m + 22 + 1)) i' =
          .ok ((lhs, .plain), i' + ((split p' e).1.kinds (split p' e).2.1).length) ∧
          relocInstr Loc.dummy lhs = (split p' e).1.wax := by
        rcases split_prim p' e with ⟨kk, hpk⟩ | ⟨o, a, b, hpk, hlt⟩
        · rw [hpk] at hd ⊢
          have hd' : (KL ts).drop i' = .ident (Convert.localName kk.val) ::
              headTok u' (split p' e).2.2 :: ((split p' e).2.2.flatMap Item.kinds ++ u' :: r').tail := by
            rw [hd]
            cases hit : (split p' e).2.2 with
            | nil => simp [OpTree.kinds, headTok]
            | cons it its =>
              obtain ⟨t, rr, ht⟩ := item_kinds_cons it
              simp [OpTree.kinds, headTok, ht]
          obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 16 * m + 22) hd'
            (identEnd_head p' u' hu' _)
          exact ⟨_, hl, rfl⟩
        · rw [hpk] at hd ⊢
          rw [kinds_paren o a b _ hlt] at hd ⊢
          have hsz : (OpTree.bin o a b).size ≤ m := by
            have hlt' : (split p' e).1.size < e.size := by
              cases e with
              | param kk => simp [split] at hpk
              | bin o' a' b' => exact split_size_lt p' o' a' b' (hnp o' a' b' rfl)
            rw [hpk] at hlt'; omega
          have hin : (KL ts).drop (i' + 1) = (OpTree.bin o a b).kinds 0 ++ .rparen ::
              ((split p' e).2.2.flatMap Item.kinds ++ u' :: r') := by
            rw [fdrop_succ hd]; simp
          obtain ⟨x, kx, hx, hxw⟩ := IH _ hsz (n' + 6) 0 .rparen _ (i' + 1) hin (Or.inl (by simp))
          rw [show n' + 6 + 16 * m + 16 = n' + 16 * m + 22 by omega] at hx
          refine ⟨x, ?_, hxw⟩
          rw [frun_operand_paren (rest := (split p' e).2.2.flatMap Item.kinds ++ u' :: r')
            (by rw [hd]; simp) hx]
          simp; omega
      -- the operator loop
      obtain ⟨x, k', hx, hxw⟩ := frun_exprTail_items (fun b => b.size ≤ m) (n' + 16 * m + 21)
        hIH p' s0 lhs .plain (split p' e).2.2 u' r' _ (fdrop_add hd) hch hu' hG
      refine ⟨x, k', ?_, by rw [hxw, hlw, hw]⟩
      rw [hfuel, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n' + 16 * m + 22 + 1 = n' + 16 * m + 21 + 1 + 1 by omega, hx, hk]
      simp [Nat.add_assoc]
    -- the general case
    by_cases hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p
    · obtain ⟨o, a, b, rfl, hlt⟩ := hp
      rw [kinds_paren o a b p hlt] at h ⊢
      have h' : (KL ts).drop i = .lparen :: ((OpTree.bin o a b).kinds 0 ++ .rparen :: u :: r) := by
        rw [h]; simp
      have hin : (KL ts).drop (i + 1) = (OpTree.bin o a b).kinds 0 ++ .rparen :: u :: r :=
        fdrop_succ h'
      obtain ⟨x, kx, hx, hxw⟩ := U (n + 6) 0 .rparen (u :: r) (i + 1) hin (Or.inl (by simp))
        (fun o' a' b' _ hl => by omega)
      rw [show n + 6 + 16 * (m + 1) + 8 = n + 16 * m + 30 by omega] at hx
      have hop := frun_operand_paren (n := n + 16 * m + 30) h' hx
      obtain ⟨s0, hs0⟩ := frun_startPos ts i
      have hend : (KL ts).drop (i + 1 + ((OpTree.bin o a b).kinds 0).length + 1) =
          ([] : List Item).flatMap Item.kinds ++ u :: r := by
        have := fdrop_add (l := .lparen :: ((OpTree.bin o a b).kinds 0 ++ [.rparen])) (r := u :: r)
          (by rw [h])
        simp at this ⊢; rw [← this]; congr 1; omega
      obtain ⟨y, ky, hy, hyw⟩ := frun_exprTail_items (fun _ => False) (n + 16 * m + 29)
        (fun b hb => hb.elim) p s0 x .plain [] u r _ hend trivial hu (by simp)
      refine ⟨y, ky, ?_, by rw [hyw]; simpa using hxw⟩
      rw [show n + 16 * (m + 1) + 16 = (n + 16 * m + 30) + 1 + 1 by omega, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n + 16 * m + 30 + 1 = n + 16 * m + 29 + 1 + 1 by omega, hy]
      simp; omega
    · have hnp : ∀ o a b, e = .bin o a b → ¬ binLvl o < p := fun o a b he hl => hp ⟨o, a, b, he, hl⟩
      obtain ⟨x, k, hx, hxw⟩ := U (n + 8) p u r i h hu hnp
      exact ⟨x, k, by rwa [show n + 8 + 16 * (m + 1) + 8 = n + 16 * (m + 1) + 16 by omega] at hx, hxw⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: production precedence climbing on rendered constant trees

This is the `CTree` analogue of `OpTreeParse`'s proof. A tree printed at level `p` splits into
a primary and tail items. The primary is now one of:
* a parameter;
* a constant leaf printed at its level, read by `operand_leafKinds`;
* a subtree that is parenthesized at its level;
* a constant rotation receiver, read by the receiver premise `RecvOK`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse
  (StopsAbove binLvl_le stopsAbove_binTok St bop binOpOf_binTok binBody_nonrot binLvl_ne4
   etBody exprTail_eq stopsAbove_of IdentEnd frun_operand_param frun_expr_unfold)

variable {t : Silmaril.Wasm.IntType}

/-- Tail items of a printed constant tree. -/
inductive Item (t : Silmaril.Wasm.IntType) where
  | binI (o : Silmaril.Wasm.IntBinOp) (b : CTree t)
  | getI (x : String)
  | callI (b : CTree t)

def Item.kinds : Item t → List Token
  | .binI o b => binTok o :: ctreeKinds (binLvl o + 1) b
  | .getI x => [.dot, .ident x]
  | .callI b => .lparen :: (ctreeKinds Render.pAssign b ++ [.rparen])

def Item.apply (w : Instr Loc) : Item t → Instr Loc
  | .binI o b => binBody o w b.wax
  | .getI x => Convert.mk (.structGet w (Convert.ident x))
  | .callI b => Convert.mk (.call w [b.wax])

def Item.tree : Item t → Option (CTree t)
  | .binI _ b => some b
  | .getI _ => none
  | .callI b => some b

/-- The primary of a printed constant tree. -/
inductive Prim (t : Silmaril.Wasm.IntType) where
  | tree (c : CTree t) (q : Nat)
  | recv (b : BitVec t.width)

def Prim.kinds : Prim t → List Token
  | .tree c q => ctreeKinds q c
  | .recv b => recvKinds t b

def Prim.wax : Prim t → Instr Loc
  | .tree c _ => c.wax
  | .recv b => litWax t b

/-- Split a tree printed at `p` into a primary and tail items. -/
def split : Nat → CTree t → Prim t × List (Item t)
  | p, .param k => (.tree (.param k) p, [])
  | p, .lit b => (.tree (.lit b) p, [])
  | p, .bin o a b =>
    if binLvl o < p then (.tree (.bin o a b) p, []) else
    if isRot o then
      match a with
      | .lit c => (.recv c, [.getI (rotName o), .callI b])
      | a => let r := split Render.pPostfix a; (r.1, r.2 ++ [.getI (rotName o), .callI b])
    else let r := split (binLvl o) a; (r.1, r.2 ++ [.binI o b])

theorem kinds_split : ∀ (p : Nat) (e : CTree t),
    ctreeKinds p e = (split p e).1.kinds ++ (split p e).2.flatMap Item.kinds
  | p, .param k => by simp [split, Prim.kinds]
  | p, .lit b => by simp [split, Prim.kinds]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, Prim.kinds]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have ih := kinds_split (binLvl o) a
        rw [ctreeKinds]
        simp [h, hr, ih, Item.kinds]
      | true =>
        simp only [ite_true]
        cases a with
        | lit c =>
          simp [ctreeKinds, h, hr, CTree.lit?, Prim.kinds, Item.kinds]
        | param k =>
          have ih := kinds_split Render.pPostfix (CTree.param (t := t) k)
          simp only
          rw [ctreeKinds]
          simp [h, hr, CTree.lit?, ih, Item.kinds]
        | bin o' a' b' =>
          have ih := kinds_split Render.pPostfix (CTree.bin o' a' b')
          simp only
          rw [ctreeKinds]
          simp [h, hr, CTree.lit?, ih, Item.kinds]

theorem wax_split : ∀ (p : Nat) (e : CTree t),
    e.wax = (split p e).2.foldl Item.apply (split p e).1.wax
  | p, .param k => rfl
  | p, .lit b => rfl
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h, Prim.wax]
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.foldl_append]
        rw [← wax_split (binLvl o) a]
        cases o <;> simp_all [isRot] <;> rfl
      | true =>
        simp only [ite_true]
        cases a with
        | lit c =>
          simp only [List.foldl_cons, List.foldl_nil, Prim.wax]
          cases o <;> simp_all [isRot] <;> rfl
        | param k =>
          simp only [List.foldl_append]
          rw [← wax_split Render.pPostfix (CTree.param (t := t) k)]
          cases o <;> simp_all [isRot] <;> rfl
        | bin o' a' b' =>
          simp only [List.foldl_append]
          rw [← wax_split Render.pPostfix (CTree.bin o' a' b')]
          cases o <;> simp_all [isRot] <;> rfl

def headTok (u : Token) : List (Item t) → Token
  | [] => u
  | it :: _ => it.kinds.headD u

/-- What the operator loop needs of an item list, ending at `u`. -/
def ChainOk (p : Nat) (u : Token) : List (Item t) → Prop
  | [] => True
  | .binI o _ :: rest => p ≤ binLvl o ∧ isRot o = false ∧
      Stops (binLvl o + 1) (headTok u rest) ∧ ChainOk p u rest
  | .getI _ :: rest => (∃ b rest', rest = .callI b :: rest') ∧ ChainOk p u rest
  | .callI _ :: rest => ChainOk p u rest

theorem item_kinds_cons (it : Item t) : ∃ t r, it.kinds = t :: r := by
  cases it <;> exact ⟨_, _, rfl⟩

theorem chainOk_append (p : Nat) (u : Token) : ∀ (xs ys : List (Item t)),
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

theorem chainOk_mono {p q : Nat} (hpq : p ≤ q) (u : Token) :
    ∀ xs : List (Item t), ChainOk q u xs → ChainOk p u xs
  | [], _ => trivial
  | .binI o b :: xs, ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, chainOk_mono hpq u xs h4⟩
  | .getI x :: xs, ⟨h1, h4⟩ => ⟨h1, chainOk_mono hpq u xs h4⟩
  | .callI b :: xs, h => chainOk_mono hpq u xs h

theorem chain_split : ∀ (p : Nat) (e : CTree t) (u : Token), StopsAbove p u →
    ChainOk p u (split p e).2
  | p, .param k, u, _ => trivial
  | p, .lit b, u, _ => trivial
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
        have h13 : binLvl o = 13 := by cases o <;> simp_all [isRot, binLvl]
        cases a with
        | lit c => exact ⟨⟨b, [], rfl⟩, trivial⟩
        | param k =>
          refine chainOk_append p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
          exact chainOk_mono (by simp [Render.pPostfix]; omega) _ _
            (chain_split Render.pPostfix (CTree.param (t := t) k) _
              (fun l hl hl' => by simp [Render.pPostfix] at hl; omega))
        | bin o' a' b' =>
          refine chainOk_append p u _ _ ?_ ⟨⟨b, [], rfl⟩, trivial⟩
          exact chainOk_mono (by simp [Render.pPostfix]; omega) _ _
            (chain_split Render.pPostfix (CTree.bin o' a' b') _
              (fun l hl hl' => by simp [Render.pPostfix] at hl; omega))

theorem items_loop {β : Type} {ts : Array LToken} (f : Nat → β → P (ForInStep β))
    (W : β → Instr Loc) (K : β → Prop) (G : CTree t → Prop) (p : Nat) (u : Token)
    (r : List Token)
    (hstop : ∀ j st i, (KL ts).drop i = u :: r → frun (f j st) i = .ok (.done st, i))
    (hbin : ∀ j st i o b v rest, G b → p ≤ binLvl o → isRot o = false →
      Stops (binLvl o + 1) v →
      (KL ts).drop i = binTok o :: (ctreeKinds (binLvl o + 1) b ++ v :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (ctreeKinds (binLvl o + 1) b).length) ∧
        W st' = Item.apply (W st) (.binI o b) ∧ K st')
    (hget : ∀ j st i x rest, (KL ts).drop i = .dot :: .ident x :: .lparen :: rest →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 2) ∧
        W st' = Item.apply (W st) (Item.getI (t := t) x) ∧ K st')
    (hcall : ∀ j st i b rest, G b →
      (KL ts).drop i = .lparen :: (ctreeKinds Render.pAssign b ++ .rparen :: rest) →
      ∃ st', frun (f j st) i =
          .ok (.yield st', i + 1 + (ctreeKinds Render.pAssign b).length + 1) ∧
        W st' = Item.apply (W st) (.callI b) ∧ K st') :
    ∀ (items : List (Item t)) (st : β) (i : Nat) (L : List Nat),
      (KL ts).drop i = items.flatMap Item.kinds ++ u :: r → ChainOk p u items →
      (∀ it ∈ items, ∀ b, it.tree = some b → G b) → items.length < L.length → K st →
      ∃ st', frun (forIn L st f) i = .ok (st', i + (items.flatMap Item.kinds).length) ∧
        W st' = items.foldl Item.apply (W st) ∧ K st'
  | [], st, i, a :: L, h, _, _, _, hk => by
    refine ⟨st, ?_, rfl, hk⟩
    rw [frun_forIn_cons, hstop a st i (by simpa using h)]
    simp
  | .binI o b :: items, st, i, a :: L, h, ⟨h1, h2, h3, h4⟩, hg, hl, _ => by
    have hv : (KL ts).drop i = binTok o :: (ctreeKinds (binLvl o + 1) b ++
        (headTok u items) :: ((items.flatMap Item.kinds ++ u :: r).tail)) := by
      rw [h]
      cases items with
      | nil => simp [Item.kinds, headTok]
      | cons x xs =>
        obtain ⟨t, r', hx⟩ := item_kinds_cons x
        have ht : headTok u (x :: xs) = t := by simp only [headTok, hx, List.headD_cons]
        rw [ht]
        simp only [List.flatMap_cons, hx, Item.kinds.eq_1, List.cons_append, List.append_assoc,
          List.tail_cons]
    obtain ⟨st', hf, hw, hk'⟩ :=
      hbin a st i o b _ _ (hg (.binI o b) (by simp) b rfl) h1 h2 h3 hv
    have hd : (KL ts).drop (i + 1 + (ctreeKinds (binLvl o + 1) b).length) =
        items.flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := binTok o :: ctreeKinds (binLvl o + 1) b)
        (r := items.flatMap Item.kinds ++ u :: r) (by rw [h]; simp [Item.kinds])
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop f W K G p u r hstop hbin hget hcall items st' _ L
      hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons]
    congr 2; omega
  | .getI x :: items, st, i, a :: L, h, ⟨⟨b, rest', hr⟩, h4⟩, hg, hl, _ => by
    subst hr
    have hv : (KL ts).drop i = .dot :: .ident x :: .lparen ::
        (ctreeKinds Render.pAssign b ++ .rparen :: (rest'.flatMap Item.kinds ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw, hk'⟩ := hget a st i x _ hv
    have hd : (KL ts).drop (i + 2) = (Item.callI b :: rest').flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := [.dot, .ident x])
        (r := (Item.callI b :: rest').flatMap Item.kinds ++ u :: r)
        (by rw [h]; simp [Item.kinds])
      simpa using this
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop f W K G p u r hstop hbin hget hcall _ st' _ L
      hd h4 (fun it hit => hg it (by simp at hit ⊢; tauto)) (by simp at hl ⊢; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega
  | .callI b :: items, st, i, a :: L, h, h4, hg, hl, _ => by
    have hv : (KL ts).drop i = .lparen ::
        (ctreeKinds Render.pAssign b ++ .rparen :: (items.flatMap Item.kinds ++ u :: r)) := by
      rw [h]; simp [Item.kinds]
    obtain ⟨st', hf, hw, hk'⟩ := hcall a st i b _ (hg (.callI b) (by simp) b rfl) hv
    have hd : (KL ts).drop (i + 1 + (ctreeKinds Render.pAssign b).length + 1) =
        items.flatMap Item.kinds ++ u :: r := by
      have := fdrop_add (l := .lparen :: (ctreeKinds Render.pAssign b ++ [.rparen]))
        (r := items.flatMap Item.kinds ++ u :: r) (by rw [h]; simp [Item.kinds])
      simp at this
      rw [← this]; congr 1; omega
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop f W K G p u r hstop hbin hget hcall items st' _ L
      hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega

theorem items_length_le : ∀ items : List (Item t),
    items.length ≤ (items.flatMap Item.kinds).length
  | [] => by simp
  | it :: items => by
    have := items_length_le items
    obtain ⟨t, r, h⟩ := item_kinds_cons it
    simp only [List.flatMap_cons, List.length_append, h, List.length_cons]; omega

/-! ## Heads of printed constant trees, for the argument list -/

/-- The tokens a printed constant tree can start with. -/
def HeadOk (t0 : Token) : Prop :=
  t0 = .lparen ∨ t0 = .minus ∨ (∃ s, t0 = .int s) ∨ ∃ k, t0 = .ident (Convert.localName k)

theorem leafKinds_head (q : Nat) (b : BitVec t.width) :
    ∃ t0 r, leafKinds t q b = t0 :: r ∧ HeadOk t0 := by
  cases t with
  | i32 =>
    simp only [leafKinds, signedKinds]
    split <;> split <;> simp [HeadOk]
  | i64 => exact ⟨_, _, rfl, Or.inl rfl⟩

theorem recvKinds_head (b : BitVec t.width) : ∃ r, recvKinds t b = .lparen :: r := by
  cases t with
  | i32 => exact ⟨_, rfl⟩
  | i64 => exact ⟨_, rfl⟩

theorem kinds_head? : ∀ (p : Nat) (c : CTree t),
    ∃ t0, (ctreeKinds p c).head? = some t0 ∧ HeadOk t0
  | _, .param k => ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨k.val, rfl⟩))⟩
  | p, .lit b => by
    obtain ⟨t0, r, h, ht⟩ := leafKinds_head (t := t) p b
    exact ⟨t0, by simp [ctreeKinds, h], ht⟩
  | p, .bin o a b => by
    by_cases h1 : binLvl o < p
    · exact ⟨_, by simp [ctreeKinds, h1], Or.inl rfl⟩
    · cases hr : isRot o with
      | true =>
        cases ha : a.lit? with
        | some c =>
          obtain ⟨r, hr'⟩ := recvKinds_head c
          exact ⟨_, by simp [ctreeKinds, h1, hr, ha, hr'], Or.inl rfl⟩
        | none =>
          obtain ⟨t0, h, ht⟩ := kinds_head? Render.pPostfix a
          exact ⟨t0, by simp [ctreeKinds, h1, hr, ha, List.head?_append, h], ht⟩
      | false =>
        obtain ⟨t0, h, ht⟩ := kinds_head? (binLvl o) a
        exact ⟨t0, by simp [ctreeKinds, h1, hr, List.head?_append, h], ht⟩

theorem kinds_head (p : Nat) (c : CTree t) : ∃ t0 r, ctreeKinds p c = t0 :: r ∧ HeadOk t0 := by
  obtain ⟨t0, h, ht⟩ := kinds_head? p c
  cases hk : ctreeKinds p c with
  | nil => simp [hk] at h
  | cons y ys => simp [hk] at h; exact ⟨y, ys, rfl, h ▸ ht⟩

theorem binTok_ne_colon (o : Silmaril.Wasm.IntBinOp) : binTok o ≠ .colon := by
  cases o <;> (try rename_i s; cases s) <;> simp [binTok]

/-- After a leading identifier, a printed constant tree ends or continues with an operator
token (`.dot` for a rotation). -/
theorem ident_next : ∀ (p : Nat) (c : CTree t) (x : String) (rest : List Token),
    ctreeKinds p c = .ident x :: rest → rest = [] ∨ ∃ o, rest.head? = some (binTok o)
  | _, .param k, x, rest, h => by simp [ctreeKinds] at h; exact Or.inl h.2
  | p, .lit b, x, rest, h => by
    exfalso
    cases t with
    | i32 =>
      simp only [ctreeKinds, leafKinds, signedKinds] at h
      split at h <;> split at h <;> simp at h
    | i64 => simp [ctreeKinds, leafKinds] at h
  | p, .bin o a b, x, rest, h => by
    by_cases h1 : binLvl o < p
    · simp [ctreeKinds, h1] at h
    · right
      cases hr : isRot o with
      | true =>
        cases ha : a.lit? with
        | some c =>
          obtain ⟨r, hr'⟩ := recvKinds_head c
          simp [ctreeKinds, h1, hr, ha, hr'] at h
        | none =>
          simp only [ctreeKinds, h1, hr, ha, ite_true, ite_false] at h
          obtain ⟨t0, r, h0, -⟩ := kinds_head Render.pPostfix a
          rw [h0] at h
          simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rcases ident_next Render.pPostfix a x r h0 with rfl | ⟨o', ho'⟩
          · exact ⟨o, by cases o <;> simp_all [isRot, binTok]⟩
          · exact ⟨o', by cases r <;> simp_all⟩
      | false =>
        simp only [ctreeKinds, h1, hr, ite_false, Bool.false_eq_true] at h
        obtain ⟨t0, r, h0, -⟩ := kinds_head (binLvl o) a
        rw [h0] at h
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases ident_next (binLvl o) a x r h0 with rfl | ⟨o', ho'⟩
        · exact ⟨o, by simp⟩
        · exact ⟨o', by cases r <;> simp_all⟩

/-- After a leading identifier, a printed constant tree never continues with `:`. -/
theorem ident_second (p : Nat) (c : CTree t) (x : String) (rest : List Token)
    (h : ctreeKinds p c = .ident x :: rest) : rest.head? ≠ some .colon := by
  rcases ident_next p c x rest h with rfl | ⟨o, ho⟩
  · simp
  · rw [ho]; simpa using binTok_ne_colon o

theorem kinds_two : ∀ b : CTree t, ctreeKinds Render.pAssign b = ctreeKinds 0 b
  | .param _ => rfl
  | .lit b => by
    cases t with
    | i32 => simp [ctreeKinds, leafKinds, leafParen, Render.pAssign]
    | i64 => rfl
  | .bin o a b => by
    have h1 : ¬ binLvl o < Render.pAssign := by cases o <;> simp [binLvl, Render.pAssign]
    simp [ctreeKinds, h1]

theorem frun_argList_one {ts : Array LToken} {m i : Nat} {b : CTree t} {rest : List Token}
    {x : Instr Loc} {k : Kind} (hd : (KL ts).drop i = ctreeKinds 0 b ++ .rparen :: rest)
    (he : frun (expr ts m 0 false) i = .ok ((x, k), i + (ctreeKinds 0 b).length)) :
    frun (argList ts (m + 1)) i = .ok ([x], i + (ctreeKinds 0 b).length + 1) := by
  obtain ⟨t0, r0, h0, hh⟩ := kinds_head 0 b
  have hd0 : (KL ts).drop i = t0 :: (r0 ++ .rparen :: rest) := by rw [hd, h0]; rfl
  have hne : t0 ≠ .rparen := by
    rcases hh with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hc : (KL ts).drop (i + (ctreeKinds 0 b).length) = .rparen :: rest := fdrop_add hd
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
  simp only [argList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs, range_cons,
    frun_forIn_cons, frun_peek hd0, hnc, Bool.false_eq_true, ↓reduceIte, hs0, frun_peek2 hd1]
  have hacc := frun_accept_no (u := .comma) hc (by simp)
  rcases hh with rfl | rfl | ⟨_, rfl⟩ | ⟨kk, rfl⟩
  · simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]
    rfl
  · simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]
    rfl
  · simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]
    rfl
  · have ht1 : t1 ≠ .colon := by
      intro hc'
      have := ident_second 0 b _ r0 h0
      cases r0 with
      | nil => simp at h1; rw [← h1.1] at hc'; cases hc'
      | cons y ys => simp at h1; simp [h1.1, hc'] at this
    cases t1 <;> first
      | exact absurd rfl ht1
      | (simp only [frun_bind, he, frun_pure, hacc, Bool.not_false, ↓reduceIte, hex]; rfl)

/-! ## The operator loop -/

theorem frun_exprTail_items {ts : Array LToken} (G : CTree t → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 →
      (KL ts).drop i = ctreeKinds p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (ctreeKinds p' b).length) ∧
        relocInstr Loc.dummy x = b.wax ∧ (k = .plain ∨ k = .call))
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item t)) (u : Token) (r : List Token)
    (i : Nat) (h : (KL ts).drop i = items.flatMap Item.kinds ++ u :: r)
    (hc : ChainOk p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b, it.tree = some b → G b)
    (hk : k = .plain ∨ k = .call) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap Item.kinds).length) ∧
      relocInstr Loc.dummy x = items.foldl Item.apply (relocInstr Loc.dummy lhs) ∧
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
      (KL ts).drop i' = binTok o :: (ctreeKinds (binLvl o + 1) b ++ v :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (ctreeKinds (binLvl o + 1) b).length) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.binI o b) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' o b v rest hGb hp hr hs hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    obtain ⟨x, kx, hx, hw, _⟩ := IH b hGb 1 (binLvl o + 1) v rest (i' + 1)
      (by have := binLvl_le o hr; omega) (fdrop_succ hd) hs
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (ctreeKinds (binLvl o + 1) b).length)
    refine ⟨(mkI (.binOp ⟨bop o, lt.loc⟩ st.1 x) sp, .plain), ?_, ?_, Or.inl rfl⟩
    · have hnl : ¬ binLvl o < p := by omega
      simp only [etBody, frun_bind, hpk, htok, binOpOf_binTok o hr, hnl, ↓reduceIte, ha, hx, hsp,
        binLvl_ne4, Bool.false_eq_true]
      rfl
    · rw [Item.apply, binBody_nonrot o hr, ← hw]; rfl
  have hget : ∀ j (st : St) i' x rest, (KL ts).drop i' = .dot :: .ident x :: .lparen :: rest →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' = .ok (.yield st', i' + 2) ∧
        relocInstr Loc.dummy st'.1 =
          Item.apply (relocInstr Loc.dummy st.1) (Item.getI (t := t) x) ∧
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
      (KL ts).drop i' = .lparen :: (ctreeKinds Render.pAssign b ++ .rparen :: rest) →
      ∃ st' : St, frun (etBody ts (N + 1) p s j st) i' =
          .ok (.yield st', i' + 1 + (ctreeKinds Render.pAssign b).length + 1) ∧
        relocInstr Loc.dummy st'.1 = Item.apply (relocInstr Loc.dummy st.1) (.callI b) ∧
        (st'.2 = .plain ∨ st'.2 = .call) := by
    intro j st i' b rest hGb hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    obtain ⟨_, ha, _⟩ := frun_advance hd
    have h1 : (KL ts).drop (i' + 1) = ctreeKinds 0 b ++ .rparen :: rest := by
      rw [fdrop_succ hd, kinds_two]
    obtain ⟨x, kx, hx, hw, _⟩ := IH b hGb 0 0 .rparen rest (i' + 1) (by omega) h1
      (Or.inl (by simp))
    have hal := frun_argList_one (m := N) h1 (by simpa using hx)
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (ctreeKinds 0 b).length + 1)
    refine ⟨(mkI (.call st.1 [x]) sp, .call), ?_, ?_, Or.inr rfl⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
        hal, hsp, kinds_two]
      rfl
    · simp only [Item.apply]; rw [← hw]; rfl
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le items
  obtain ⟨st', hl, hw, hk'⟩ := items_loop (etBody ts (N + 1) p s)
    (fun st : St => relocInstr Loc.dummy st.1) (fun st : St => st.2 = .plain ∨ st.2 = .call)
    G p u r hstop hbin hget hcall items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG
    (by simp; omega) hk
  refine ⟨st'.1, st'.2, ?_, hw, hk'⟩
  rw [exprTail_eq, frun_bind, hl]
  rfl

/-! ## Primaries and sizes -/

theorem csize_pos : ∀ e : CTree t, 1 ≤ CTree.csize e
  | .param _ => le_refl _
  | .lit _ => le_refl _
  | .bin _ a b => by simp [CTree.csize]

theorem split_prim : ∀ (p : Nat) (e : CTree t),
    (∃ k q, (split p e).1 = .tree (.param k) q) ∨
      (∃ b q, (split p e).1 = .tree (.lit b) q) ∨
      (∃ o a b q, (split p e).1 = .tree (.bin o a b) q ∧ binLvl o < q) ∨
      (∃ b, (split p e).1 = .recv b)
  | p, .param k => Or.inl ⟨k, p, rfl⟩
  | p, .lit b => Or.inr (Or.inl ⟨b, p, rfl⟩)
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp only [h, ite_true]; exact Or.inr (Or.inr (Or.inl ⟨o, a, b, p, rfl, h⟩))
    · simp only [h, ite_false]
      cases hr : isRot o with
      | false => simp only [Bool.false_eq_true, ite_false]; exact split_prim _ a
      | true =>
        simp only [ite_true]
        cases a with
        | lit c => exact Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))
        | param k => exact split_prim _ (CTree.param k)
        | bin o' a' b' => exact split_prim _ (CTree.bin o' a' b')

/-- The primary is no bigger than the tree, and strictly smaller under a node. -/
theorem split_tree_size : ∀ (p : Nat) (e : CTree t) (c : CTree t) (q : Nat),
    (split p e).1 = .tree c q → CTree.csize c ≤ CTree.csize e ∧
      (∀ o a b, e = .bin o a b → ¬ binLvl o < p → CTree.csize c < CTree.csize e)
  | p, .param k, c, q, h => by
    simp [split] at h; obtain ⟨rfl, -⟩ := h
    exact ⟨le_refl _, fun _ _ _ h => by cases h⟩
  | p, .lit b, c, q, h => by
    simp [split] at h; obtain ⟨rfl, -⟩ := h
    exact ⟨le_refl _, fun _ _ _ h => by cases h⟩
  | p, .bin o a b, c, q, h => by
    unfold split at h
    by_cases hl : binLvl o < p
    · simp only [hl, ite_true, Prim.tree.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨le_refl _, fun o' a' b' he hl' => by cases he; exact absurd hl hl'⟩
    · simp only [hl, ite_false] at h
      have key : CTree.csize c ≤ CTree.csize a := by
        cases hr : isRot o with
        | false =>
          simp only [hr, Bool.false_eq_true, ite_false] at h
          exact (split_tree_size _ a c q h).1
        | true =>
          simp only [hr, ite_true] at h
          cases a with
          | lit c' => simp at h
          | param k => exact (split_tree_size _ (CTree.param k) c q h).1
          | bin o' a' b' => exact (split_tree_size _ (CTree.bin o' a' b') c q h).1
      refine ⟨by simp [CTree.csize]; omega, fun _ _ _ _ _ => by simp [CTree.csize]; omega⟩

theorem split_items_size : ∀ (p : Nat) (e : CTree t), ∀ it ∈ (split p e).2, ∀ b,
    it.tree = some b → CTree.csize b < CTree.csize e
  | p, .param k => by simp [split]
  | p, .lit b => by simp [split]
  | p, .bin o a b => by
    unfold split
    by_cases h : binLvl o < p
    · simp [h]
    · simp only [h, ite_false]
      intro it hit c hc
      cases hr : isRot o with
      | false =>
        simp only [hr, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · have := split_items_size _ a it hit c hc
          simp [CTree.csize]; omega
        · simp [Item.tree] at hc; subst hc; simp [CTree.csize]; omega
      | true =>
        simp only [hr, ite_true] at hit
        have hb : ∀ it, it = Item.getI (t := t) (rotName o) ∨ it = Item.callI b →
            it.tree = some c → CTree.csize c < CTree.csize (CTree.bin o a b) := by
          rintro it (rfl | rfl) hc
          · simp [Item.tree] at hc
          · simp [Item.tree] at hc; subst hc; simp [CTree.csize]; omega
        cases a with
        | lit c' =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          exact hb it hit hc
        | param k =>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with hit | hit
          · have := split_items_size _ (CTree.param (t := t) k) it hit c hc
            simp [CTree.csize] at this ⊢; omega
          · exact hb it hit hc
        | bin o' a' b' =>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with hit | hit
          · have := split_items_size _ (CTree.bin o' a' b') it hit c hc
            simp only [CTree.csize] at this ⊢; omega
          · exact hb it hit hc

/-- Behind a constant-leaf primary, the items start with an infix operator, if at all. -/
theorem split_lit_head : ∀ (p : Nat) (e : CTree t) (b : BitVec t.width) (q : Nat),
    (split p e).1 = .tree (.lit b) q →
      (split p e).2 = [] ∨ ∃ o b' rest, (split p e).2 = .binI o b' :: rest
  | p, .param k, b, q, h => by simp [split] at h
  | p, .lit b', b, q, h => Or.inl rfl
  | p, .bin o a c, b, q, h => by
    unfold split at h ⊢
    by_cases hl : binLvl o < p
    · simp [hl] at h
    · simp only [hl, ite_false] at h ⊢
      cases hr : isRot o with
      | false =>
        simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
        right
        rcases split_lit_head _ a b q h with h' | ⟨o', b', rest, h'⟩
        · exact ⟨o, c, [], by simp [h']⟩
        · exact ⟨o', b', rest ++ [.binI o c], by simp [h']⟩
      | true =>
        simp only [hr, ite_true] at h ⊢
        cases a with
        | lit c' => simp at h
        | param k => simp [split] at h
        | bin o' a' b' =>
          right
          rcases split_lit_head _ (CTree.bin o' a' b') b q h with h' | ⟨o'', b'', rest, h'⟩
          · exfalso
            -- a non-literal receiver at postfix level never splits to a bare constant leaf
            unfold split at h h'
            by_cases hl' : binLvl o' < Render.pPostfix
            · simp [hl'] at h
            · simp only [hl', ite_false] at h h'
              cases hr' : isRot o' with
              | false => simp [hr'] at h'
              | true =>
                simp only [hr', ite_true] at h h'
                cases a' <;> simp at h h'
          · exact ⟨o'', b'', rest ++ [.getI (rotName o), .callI c], by simp [h']⟩

theorem flat_head (u : Token) (r : List Token) (items : List (Item t)) :
    items.flatMap Item.kinds ++ u :: r =
      headTok u items :: (items.flatMap Item.kinds ++ u :: r).tail := by
  cases items with
  | nil => rfl
  | cons it its =>
    obtain ⟨t0, rr, ht⟩ := item_kinds_cons it
    simp [headTok, ht]

theorem identEnd_head (p : Nat) (u : Token) (hu : Stops p u) :
    ∀ items : List (Item t), IdentEnd (headTok u items)
  | [] => by
    rcases hu with h | ⟨q, b, hq, _⟩
    · simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [IdentEnd, headTok]
    · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp [binOpOf?] at hq)
  | .binI o b :: _ => by
    simp only [headTok, Item.kinds, List.headD_cons]
    cases o <;> (rename_i s; cases s) <;> simp [IdentEnd, binTok]
  | .getI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]
  | .callI _ :: _ => by simp [headTok, Item.kinds, IdentEnd]

theorem kinds_paren (o : Silmaril.Wasm.IntBinOp) (a b : CTree t) (q : Nat) (h : binLvl o < q) :
    ctreeKinds q (.bin o a b) = .lparen :: (ctreeKinds 0 (.bin o a b) ++ [.rparen]) := by
  have h0 : ¬ binLvl o < 0 := by omega
  simp only [ctreeKinds, h, h0, ite_true, ite_false]

/-! ## The precedence theorem -/

theorem frun_expr_ctree (hrecv : RecvOK t) {ts : Array LToken} :
    ∀ (m : Nat) (e : CTree t), CTree.csize e ≤ m →
    ∀ (n p : Nat) (u : Token) (r : List Token) (i : Nat), p ≤ 13 →
      (KL ts).drop i = ctreeKinds p e ++ u :: r → Stops p u →
      ∃ x k, frun (expr ts (n + 16 * m + 16) p false) i =
          .ok ((x, k), i + (ctreeKinds p e).length) ∧
        relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call)
  | 0, e, hs, _, _, _, _, _, _, _, _ => absurd hs (by have := csize_pos e; omega)
  | m + 1, e, hs, n, p, u, r, i, hp13, h, hu => by
    have IH := frun_expr_ctree hrecv (ts := ts) m
    -- the unparenthesized case, at any level where `e` needs no parentheses
    have U : ∀ n' p' u' r' i', p' ≤ 13 → (KL ts).drop i' = ctreeKinds p' e ++ u' :: r' →
        Stops p' u' → (∀ o a b, e = .bin o a b → ¬ binLvl o < p') →
        ∃ x k, frun (expr ts (n' + 16 * (m + 1) + 8) p' false) i' =
            .ok ((x, k), i' + (ctreeKinds p' e).length) ∧ relocInstr Loc.dummy x = e.wax ∧
            (k = .plain ∨ k = .call) := by
      intro n' p' u' r' i' hp' h' hu' hnp
      have hk := kinds_split p' e
      have hw := wax_split p' e
      have hch := chain_split p' e u' (stopsAbove_of p' u' hu')
      have hG : ∀ it ∈ (split p' e).2, ∀ b, it.tree = some b → CTree.csize b ≤ m := by
        intro it hit b hb
        have := split_items_size p' e it hit b hb
        omega
      have hd : (KL ts).drop i' = (split p' e).1.kinds ++
          ((split p' e).2.flatMap Item.kinds ++ u' :: r') := by rw [h', hk]; simp
      have hd2 : (KL ts).drop i' = (split p' e).1.kinds ++ headTok u' (split p' e).2 ::
          ((split p' e).2.flatMap Item.kinds ++ u' :: r').tail := by
        rw [hd]; congr 1; exact flat_head _ _ _
      obtain ⟨s0, hs0⟩ := frun_startPos ts i'
      have hfuel : n' + 16 * (m + 1) + 8 = (n' + 16 * m + 22) + 1 + 1 := by omega
      have hIH : ∀ b : CTree t, CTree.csize b ≤ m → ∀ c p'' v rest j, p'' ≤ 13 →
          (KL ts).drop j = ctreeKinds p'' b ++ v :: rest →
          Stops p'' v → ∃ x k, frun (expr ts (n' + 16 * m + 21 + c) p'' false) j =
            .ok ((x, k), j + (ctreeKinds p'' b).length) ∧ relocInstr Loc.dummy x = b.wax ∧
            (k = .plain ∨ k = .call) := by
        intro b hb c p'' v rest j hp'' hj hv
        have := IH b hb (n' + 5 + c) p'' v rest j hp'' hj hv
        rwa [show n' + 5 + c + 16 * m + 16 = n' + 16 * m + 21 + c by omega] at this
      -- the primary
      obtain ⟨lhs, hop, hlw⟩ : ∃ lhs, frun (operand ts (n' + 16 * m + 22 + 1)) i' =
          .ok ((lhs, .plain), i' + ((split p' e).1.kinds).length) ∧
          relocInstr Loc.dummy lhs = (split p' e).1.wax := by
        rcases split_prim p' e with ⟨kk, q, hpk⟩ | ⟨b, q, hpk⟩ |
            ⟨o, a, b, q, hpk, hlt⟩ | ⟨b, hpk⟩
        · rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, ctreeKinds, List.cons_append, List.nil_append] at hd2 ⊢
          obtain ⟨l, hl⟩ := frun_operand_param (n := n' + 16 * m + 22) hd2
            (identEnd_head p' u' hu' _)
          exact ⟨_, hl, rfl⟩
        · have hstop : leafParen t q b = false → Stops 13 (headTok u' (split p' e).2) := by
            intro _
            rcases split_lit_head p' e b q hpk with he | ⟨o, b', rest, he⟩
            · rw [he]; exact CTreeLeafParse.stops_mono hp' hu'
            · have hc := hch
              rw [he] at hc
              obtain ⟨-, hr, -, -⟩ := hc
              rw [he]
              simp only [headTok, Item.kinds, List.headD_cons]
              exact Or.inr ⟨binLvl o, bop o, binOpOf_binTok o hr,
                by have := binLvl_le o hr; omega⟩
          rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, ctreeKinds] at hd2 ⊢
          obtain ⟨x, hx, hxw⟩ := CTreeLeafParse.operand_leafKinds t q b
            (n := n' + 16 * m + 17) hd2 hstop
          exact ⟨x, hx, by simpa [Prim.wax, CTree.wax] using hxw⟩
        · rw [hpk] at hd ⊢
          simp only [Prim.kinds, Prim.wax] at hd ⊢
          rw [kinds_paren o a b _ hlt] at hd ⊢
          have hsz : CTree.csize (CTree.bin o a b) ≤ m := by
            have h2 := (split_tree_size p' e _ q hpk).2
            cases e with
            | bin o' a' b' => have := h2 o' a' b' rfl (hnp o' a' b' rfl); omega
            | param kk => simp [split] at hpk
            | lit bb => simp [split] at hpk
          have hin : (KL ts).drop (i' + 1) = ctreeKinds 0 (CTree.bin o a b) ++ .rparen ::
              ((split p' e).2.flatMap Item.kinds ++ u' :: r') := by
            rw [fdrop_succ hd]; simp
          obtain ⟨x, kx, hx, hxw, _⟩ := IH _ hsz (n' + 6) 0 .rparen _ (i' + 1) (by omega) hin
            (Or.inl (by simp))
          rw [show n' + 6 + 16 * m + 16 = n' + 16 * m + 22 by omega] at hx
          refine ⟨x, ?_, hxw⟩
          rw [CTreeLeafParse.operand_paren_any (r₀ := ctreeKinds 0 (CTree.bin o a b) ++ .rparen ::
              ((split p' e).2.flatMap Item.kinds ++ u' :: r')) (by rw [hd]; simp) hx
            (fdrop_add hin)]
          simp; omega
        · rw [hpk] at hd2 ⊢
          simp only [Prim.kinds, Prim.wax] at hd2 ⊢
          obtain ⟨x, hx, hxw⟩ := hrecv (n := n' + 16 * m + 17) hd2
          exact ⟨x, hx, hxw⟩
      -- the operator loop
      obtain ⟨x, k', hx, hxw, hk'⟩ := frun_exprTail_items (fun b => CTree.csize b ≤ m)
        (n' + 16 * m + 21) hIH p' s0 lhs .plain (split p' e).2 u' r' _ (fdrop_add hd) hch hu' hG
        (Or.inl rfl)
      refine ⟨x, k', ?_, by rw [hxw, hlw, hw], hk'⟩
      rw [hfuel, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n' + 16 * m + 22 + 1 = n' + 16 * m + 21 + 1 + 1 by omega, hx, hk]
      simp [Nat.add_assoc]
    -- the general case
    by_cases hp : ∃ o a b, e = .bin o a b ∧ binLvl o < p
    · obtain ⟨o, a, b, rfl, hlt⟩ := hp
      rw [kinds_paren o a b p hlt] at h ⊢
      have h' : (KL ts).drop i =
          .lparen :: (ctreeKinds 0 (CTree.bin o a b) ++ .rparen :: u :: r) := by
        rw [h]; simp
      have hin : (KL ts).drop (i + 1) = ctreeKinds 0 (CTree.bin o a b) ++ .rparen :: u :: r :=
        fdrop_succ h'
      obtain ⟨x, kx, hx, hxw, _⟩ := U (n + 6) 0 .rparen (u :: r) (i + 1) (by omega) hin
        (Or.inl (by simp)) (fun o' a' b' _ hl => by omega)
      rw [show n + 6 + 16 * (m + 1) + 8 = n + 16 * m + 30 by omega] at hx
      have hj := fdrop_add hin
      have hop := CTreeLeafParse.operand_paren_any (n := n + 16 * m + 30) h' hx hj
      obtain ⟨s0, hs0⟩ := frun_startPos ts i
      have hend : (KL ts).drop (i + 1 + (ctreeKinds 0 (CTree.bin o a b)).length + 1) =
          ([] : List (Item t)).flatMap Item.kinds ++ u :: r := by
        simpa using fdrop_succ hj
      obtain ⟨y, ky, hy, hyw, hky⟩ := frun_exprTail_items (fun _ => False) (n + 16 * m + 29)
        (fun b hb => hb.elim) p s0 x .plain [] u r _ hend trivial hu (by simp) (Or.inl rfl)
      refine ⟨y, ky, ?_, by rw [hyw]; simpa using hxw, hky⟩
      rw [show n + 16 * (m + 1) + 16 = (n + 16 * m + 30) + 1 + 1 by omega, frun_expr_unfold]
      simp only [frun_bind, hs0, hop]
      rw [show n + 16 * m + 30 + 1 = n + 16 * m + 29 + 1 + 1 by omega, hy]
      simp; omega
    · have hnp : ∀ o a b, e = .bin o a b → ¬ binLvl o < p :=
        fun o a b he hl => hp ⟨o, a, b, he, hl⟩
      obtain ⟨x, k, hx, hxw, hk⟩ := U (n + 8) p u r i hp13 h hu hnp
      exact ⟨x, k, by rwa [show n + 8 + 16 * (m + 1) + 8 = n + 16 * (m + 1) + 16 by omega] at hx,
        hxw, hk⟩

/-! ## The module: the two-parameter `run` module around the expression statement -/

theorem kinds_low (p : Nat) (hp : p ≤ 2) : ∀ c : CTree t, ctreeKinds p c = ctreeKinds 0 c
  | .param _ => rfl
  | .lit b => by
    cases t with
    | i32 =>
      have : ¬ 12 < p := by omega
      simp [ctreeKinds, leafKinds, leafParen, this]
    | i64 => rfl
  | .bin o a b => by
    have h1 : ¬ binLvl o < p := by cases o <;> simp [binLvl] <;> omega
    simp [ctreeKinds, h1]

theorem csize_le_kinds : ∀ (p : Nat) (c : CTree t), CTree.csize c ≤ (ctreeKinds p c).length
  | _, .param _ => by simp [CTree.csize, ctreeKinds]
  | p, .lit b => by
    obtain ⟨t0, r, h, -⟩ := leafKinds_head (t := t) p b
    simp [CTree.csize, ctreeKinds, h]
  | p, .bin o a b => by
    have hb := csize_le_kinds Render.pAssign b
    have hb' := csize_le_kinds (binLvl o + 1) b
    have ha' := csize_le_kinds (binLvl o) a
    cases hr : isRot o with
    | false =>
      by_cases h1 : binLvl o < p <;>
        simp only [ctreeKinds, h1, hr, ite_true, ite_false, Bool.false_eq_true, CTree.csize,
          List.length_append, List.length_cons, List.length_nil] <;> omega
    | true =>
      cases a with
      | lit c =>
        obtain ⟨r, hrv⟩ := recvKinds_head c
        by_cases h1 : binLvl o < p <;>
          simp only [ctreeKinds, h1, hr, CTree.lit?, hrv, ite_true, ite_false, CTree.csize,
            List.length_append, List.length_cons, List.length_nil] <;> omega
      | param k =>
        have ha := csize_le_kinds Render.pPostfix (CTree.param (t := t) k)
        by_cases h1 : binLvl o < p <;>
          simp only [ctreeKinds, h1, hr, CTree.lit?, ite_true, ite_false, CTree.csize,
            List.length_append, List.length_cons, List.length_nil] at ha ⊢ <;> omega
      | bin o' a' b' =>
        have ha := csize_le_kinds Render.pPostfix (CTree.bin o' a' b')
        by_cases h1 : binLvl o < p <;>
          simp only [ctreeKinds, h1, hr, CTree.lit?, ite_true, ite_false, CTree.csize,
            List.length_append, List.length_cons, List.length_nil] at ha ⊢ <;> omega

theorem binTok_stmt (o : Silmaril.Wasm.IntBinOp) :
    binTok o ≠ .equal ∧ compoundOp? (binTok o) = none := by
  cases o <;> (try rename_i s; cases s) <;> exact ⟨by simp [binTok], rfl⟩

theorem ctreeModKinds_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeModKinds t c = boundModKinds t (ctreeKinds 0 c ++ [.semi]) := by
  rw [← kinds_low Render.pStmt (by simp [Render.pStmt]) c]
  simp [ctreeModKinds, boundModKinds, boundPrefixKinds]

theorem ctreeAst_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeAst t c = boundModuleAst t [c.wax] := rfl

/-- The expression statement `c;` before `}` at the body cursor, at every statement fuel from
`16 * CTree.csize c + 18`. -/
theorem boundStmts_ctree (hrecv : RecvOK t) {ts : Array LToken} (c : CTree t)
    (h : ts.toList.map (·.tok) = boundModKinds t (ctreeKinds 0 c ++ [.semi])) :
    BoundStmtsFrom ts (ctreeKinds 0 c ++ [.semi]) [c.wax] (16 * CTree.csize c + 18) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 * CTree.csize c + 18 :=
    ⟨n - (16 * CTree.csize c + 18), by omega⟩
  have h34 : (KL ts).drop 34 = ctreeKinds 0 c ++ .semi :: .rbrace :: [.eof] := by
    have h' : KL ts = boundPrefixKinds t ++ (ctreeKinds 0 c ++ [.semi] ++ [.rbrace, .eof]) := by
      simpa [KL, boundModKinds] using h
    rw [h']
    simp [boundPrefixKinds]
  obtain ⟨x, k, he, hw, hk⟩ :=
    frun_expr_ctree hrecv (CTree.csize c) c (le_refl _) m 0 .semi _ 34
    (by omega) h34 (Or.inl (by simp))
  have hq : (KL ts).drop (34 + (ctreeKinds 0 c).length) = .semi :: .rbrace :: [.eof] :=
    fdrop_add h34
  have hend : 34 + (ctreeKinds 0 c).length + 1 = 34 + (ctreeKinds 0 c ++ [Token.semi]).length := by
    simp; omega
  obtain ⟨t0, r0, h0, hh⟩ := kinds_head 0 c
  have hpos : 34 < 34 + (ctreeKinds 0 c).length := by simp [h0]
  have hd : (KL ts).drop 34 = t0 :: (r0 ++ .semi :: .rbrace :: [.eof]) := by rw [h34, h0]; rfl
  refine ⟨[x], ?_, by simp [hw]⟩
  have hnil : StmtListParse.StmtSeq ts (m + 16 * CTree.csize c + 16 + 2)
      (34 + (ctreeKinds 0 c).length + 1) []
      (34 + (ctreeKinds 0 c ++ [Token.semi]).length) := by
    rw [hend]; exact StmtListParse.stmtSeq_nil
  rw [show m + 16 * CTree.csize c + 18 = m + 16 * CTree.csize c + 16 + 2 by omega]
  rcases hh with rfl | rfl | ⟨_, rfl⟩ | ⟨kk, rfl⟩
  · exact StmtListParse.stmtSeq_cons_lit hd (Or.inr (Or.inl rfl)) he hk hpos hq hnil
  · exact StmtListParse.stmtSeq_cons_lit hd (Or.inl rfl) he hk hpos hq hnil
  · exact StmtListParse.stmtSeq_cons_lit hd
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))) he hk hpos hq hnil
  · obtain ⟨u, r1, h1⟩ : ∃ u r1, r0 ++ .semi :: .rbrace :: [.eof] = u :: r1 := by
      cases r0 with
      | nil => exact ⟨_, _, rfl⟩
      | cons y ys => exact ⟨_, _, rfl⟩
    have hu : u ≠ .equal ∧ compoundOp? u = none := by
      rcases ident_next 0 c _ r0 h0 with rfl | ⟨o, ho⟩
      · simp at h1; rw [← h1.1]; exact ⟨by simp, rfl⟩
      · cases r0 with
        | nil => simp at ho
        | cons y ys =>
          simp at ho h1; rw [← h1.1, ho]; exact binTok_stmt o
    rw [h1] at hd
    exact StmtListParse.stmtSeq_cons_ident hd hu.1 hu.2 he hk hpos (by rw [hq]) hnil

/-- **The constant-tree module parses back, up to locations**, given the receiver premise. -/
theorem parseTokens_ctree (hrecv : RecvOK t) {ts : Array LToken} (c : CTree t)
    (h : ts.toList.map (·.tok) = ctreeModKinds t c) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ctreeAst t c) := by
  rw [ctreeModKinds_eq] at h
  have hks := csize_le_kinds 0 c
  have hlen := congrArg List.length h
  simp only [List.length_map, Array.length_toList, boundModKinds, boundPrefixKinds,
    List.length_append, List.length_cons, List.length_nil] at hlen
  obtain ⟨p, hp, hr⟩ := parseTokens_boundBody (boundStmts_ctree hrecv c h) (by omega) h
  exact ⟨p, hp, (sameUpToLoc_iff Loc.dummy).mpr (by rw [ctreeAst_eq, ← hr,
    relocModule_relocModule])⟩

/-- `Task.parseCTree`, given the receiver premise. -/
theorem parseCTree_of (hrecv : RecvOK t) (c : CTree t) : Task.parseCTree t c :=
  fun _ h => parseTokens_ctree hrecv c h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
-- Scoped to this proof module: the parser's range loops unfold only with the bodies of
-- `Init.Data.Range.Basic` visible (as in #8446).
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production operator loop, generic over the printed tree family

`Parse.exprTail`'s loop body (`etBody`, `exprTail_eq`) steps through a list of tail items after a
primary. Each item is an infix operator with its right operand, `.name`, or a one-argument call.
Nothing here depends on what the operands are. A tree family supplies only:
* `K : Nat → α → List Token`, its token kinds at a precedence level;
* `W : α → Instr Loc`, its expression;
* at the use site of `frun_exprTail_items`, a parse of every operand (`IH`), the argument-list
  step (`hArg`), and `K 2 = K 0` (`hK2`).

`items_loop` and `frun_exprTail_items` are then shared by the operator-tree (`OpTreeParse`) and
constant-tree (`CTreeExprParse`) precedence theorems. Before this, each kept its own copy.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (range_cons size_of_drop)

/-! ## The loop body -/

theorem binLvl_le (o : Silmaril.Wasm.IntBinOp) (h : isRot o = false) : binLvl o ≤ 10 := by
  cases o <;> simp_all [isRot, binLvl]


abbrev St := Instr Loc × Kind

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


/-! ## Tail items, generic in the operand family -/

variable {α : Type}

/-- Tail items of a printed expression whose operands are `α`. -/
inductive Item (α : Type) where
  | binI (o : Silmaril.Wasm.IntBinOp) (b : α)
  | getI (x : String)
  | callI (b : α)

def Item.kinds (K : Nat → α → List Token) : Item α → List Token
  | .binI o b => binTok o :: K (binLvl o + 1) b
  | .getI x => [.dot, .ident x]
  | .callI b => .lparen :: (K 2 b ++ [.rparen])

def Item.apply (W : α → Instr Loc) (w : Instr Loc) : Item α → Instr Loc
  | .binI o b => binBody o w (W b)
  | .getI x => Convert.mk (.structGet w (Convert.ident x))
  | .callI b => Convert.mk (.call w [W b])

def Item.tree : Item α → Option α
  | .binI _ b => some b
  | .getI _ => none
  | .callI b => some b

def headTok (K : Nat → α → List Token) (u : Token) : List (Item α) → Token
  | [] => u
  | it :: _ => (it.kinds K).headD u

/-- What the operator loop needs of an item list, ending at `u`. -/
def ChainOk (K : Nat → α → List Token) (p : Nat) (u : Token) : List (Item α) → Prop
  | [] => True
  | .binI o _ :: rest => p ≤ binLvl o ∧ isRot o = false ∧
      Stops (binLvl o + 1) (headTok K u rest) ∧ ChainOk K p u rest
  | .getI _ :: rest => (∃ b rest', rest = .callI b :: rest') ∧ ChainOk K p u rest
  | .callI _ :: rest => ChainOk K p u rest

theorem item_kinds_cons (K : Nat → α → List Token) (it : Item α) :
    ∃ t r, it.kinds K = t :: r := by
  cases it <;> exact ⟨_, _, rfl⟩

theorem headTok_cons (K : Nat → α → List Token) (u v : Token) (it : Item α)
    (xs : List (Item α)) :
    headTok K u (it :: xs) = headTok K v (it :: xs) := by
  obtain ⟨t, r, h⟩ := item_kinds_cons K it
  simp [headTok, h]

theorem chainOk_append (K : Nat → α → List Token) (p : Nat) (u : Token) :
    ∀ (xs ys : List (Item α)),
    ChainOk K p (headTok K u ys) xs → ChainOk K p u ys → ChainOk K p u (xs ++ ys)
  | [], ys, _, h => h
  | .binI o b :: xs, ys, ⟨h1, h2, h3, h4⟩, hy => by
    refine ⟨h1, h2, ?_, chainOk_append K p u xs ys h4 hy⟩
    cases xs with
    | nil => simpa [headTok] using h3
    | cons x xs =>
      obtain ⟨t, r, hx⟩ := item_kinds_cons K x
      have e : (x :: xs).append ys = x :: (xs ++ ys) := rfl
      simp only [e, headTok, hx, List.headD_cons] at h3 ⊢
      exact h3
  | .getI x :: xs, ys, ⟨⟨b, r, hr⟩, h4⟩, hy => by
    refine ⟨⟨b, r ++ ys, by simp [hr]⟩, chainOk_append K p u xs ys h4 hy⟩
  | .callI b :: xs, ys, h, hy => chainOk_append K p u xs ys h hy

theorem chainOk_mono (K : Nat → α → List Token) {p q : Nat} (hpq : p ≤ q) (u : Token) :
    ∀ xs : List (Item α), ChainOk K q u xs → ChainOk K p u xs
  | [], _ => trivial
  | .binI o b :: xs, ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, chainOk_mono K hpq u xs h4⟩
  | .getI x :: xs, ⟨h1, h4⟩ => ⟨h1, chainOk_mono K hpq u xs h4⟩
  | .callI b :: xs, h => chainOk_mono K hpq u xs h

theorem items_loop {β : Type} {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc) (f : Nat → β → P (ForInStep β))
    (WS : β → Instr Loc) (KS : β → Prop) (G : α → Prop) (p : Nat) (u : Token)
    (r : List Token)
    (hstop : ∀ j st i, (KL ts).drop i = u :: r → frun (f j st) i = .ok (.done st, i))
    (hbin : ∀ j st i o b v rest, G b → p ≤ binLvl o → isRot o = false →
      Stops (binLvl o + 1) v →
      (KL ts).drop i = binTok o :: (K (binLvl o + 1) b ++ v :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (K (binLvl o + 1) b).length) ∧
        WS st' = Item.apply W (WS st) (.binI o b) ∧ KS st')
    (hget : ∀ j st i x rest, (KL ts).drop i = .dot :: .ident x :: .lparen :: rest →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 2) ∧
        WS st' = Item.apply W (WS st) (Item.getI x) ∧ KS st')
    (hcall : ∀ j st i b rest, G b → (KL ts).drop i = .lparen :: (K 2 b ++ .rparen :: rest) →
      ∃ st', frun (f j st) i = .ok (.yield st', i + 1 + (K 2 b).length + 1) ∧
        WS st' = Item.apply W (WS st) (.callI b) ∧ KS st') :
    ∀ (items : List (Item α)) (st : β) (i : Nat) (L : List Nat),
      (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r → ChainOk K p u items →
      (∀ it ∈ items, ∀ b, it.tree = some b → G b) → items.length < L.length → KS st →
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
      hbin a st i o b _ _ (hg (.binI o b) (by simp) b rfl) h1 h2 h3 hv
    have hd : (KL ts).drop (i + 1 + (K (binLvl o + 1) b).length) =
        items.flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := binTok o :: K (binLvl o + 1) b)
        (r := items.flatMap (Item.kinds K) ++ u :: r) (by rw [h]; simp [Item.kinds])
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop K W f WS KS G p u r hstop hbin hget hcall items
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
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop K W f WS KS G p u r hstop hbin hget hcall _ st'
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
    obtain ⟨st', hf, hw, hk'⟩ := hcall a st i b _ (hg (.callI b) (by simp) b rfl) hv
    have hd : (KL ts).drop (i + 1 + (K 2 b).length + 1) =
        items.flatMap (Item.kinds K) ++ u :: r := by
      have := fdrop_add (l := .lparen :: (K 2 b ++ [.rparen]))
        (r := items.flatMap (Item.kinds K) ++ u :: r) (by rw [h]; simp [Item.kinds])
      simp at this
      rw [← this]; congr 1; omega
    obtain ⟨st'', hr, hw', hk''⟩ := items_loop K W f WS KS G p u r hstop hbin hget hcall items
      st' _ L hd h4 (fun it hit => hg it (by simp [hit])) (by simp at hl; omega) hk'
    refine ⟨st'', ?_, by rw [hw', hw]; rfl, hk''⟩
    rw [frun_forIn_cons, hf]
    simp only [hr, Item.kinds, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    congr 2; omega

theorem items_length_le (K : Nat → α → List Token) : ∀ items : List (Item α),
    items.length ≤ (items.flatMap (Item.kinds K)).length
  | [] => by simp
  | it :: items => by
    have := items_length_le K items
    obtain ⟨t, r, h⟩ := item_kinds_cons K it
    simp only [List.flatMap_cons, List.length_append, h, List.length_cons]; omega

/-! ## The operator loop, from a parse of every operand -/

theorem frun_exprTail_items {ts : Array LToken} (K : Nat → α → List Token)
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
        relocInstr Loc.dummy x = W b ∧ (k = .plain ∨ k = .call))
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b, it.tree = some b → G b) (hk : k = .plain ∨ k = .call) :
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
    obtain ⟨x, kx, hx, hw, _⟩ := IH b hGb 1 (binLvl o + 1) v rest (i' + 1)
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
    obtain ⟨x, kx, hx, hw, _⟩ := IH b hGb 0 0 .rparen rest (i' + 1) (by omega) h1
      (Or.inl (by simp))
    have hal := hArg (m := N) h1 (by simpa using hx)
    obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i' + 1 + (K 0 b).length + 1)
    refine ⟨(mkI (.call st.1 [x]) sp, .call), ?_, ?_, Or.inr rfl⟩
    · simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, ha,
        hal, hsp, hK2]
      rfl
    · simp only [Item.apply]; rw [← hw]; rfl
  have hsz := congrArg List.length h
  simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_append,
    List.length_cons] at hsz
  have hlen := items_length_le K items
  obtain ⟨st', hl, hw, hk'⟩ := items_loop K W (etBody ts (N + 1) p s)
    (fun st : St => relocInstr Loc.dummy st.1) (fun st : St => st.2 = .plain ∨ st.2 = .call)
    G p u r hstop hbin hget hcall items (lhs, k) i (List.range' 0 (ts.size + 1)) h hc hG
    (by simp; omega) hk
  refine ⟨st'.1, st'.2, ?_, hw, hk'⟩
  rw [exprTail_eq, frun_bind, hl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

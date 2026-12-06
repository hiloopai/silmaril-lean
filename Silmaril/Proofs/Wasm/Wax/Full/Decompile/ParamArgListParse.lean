module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: argument-list and call cursors

* `frun_argList_nil` and `frun_argList`: production `argList` reads `)` alone, or a whole
  `ArgSeq` and its `)`.
* `frun_etBody_call`: one `exprTail` iteration at `(` reads a call from any `argList` result.
* `frun_expr_call`: an identifier callee, its arguments, and a level-zero stop, as a whole
  `expr`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse

abbrev Acc := Array (Instr Loc)

/-- The loop body of `argList`, as elaborated. -/
def alBody (ts : Array LToken) (n : Nat) : Nat → Acc → P (ForInStep Acc) :=
  fun _ acc => do
    let t ← peek ts
    if (t == Token.rparen) = true then pure (ForInStep.done acc)
    else do
      let s ← startPos ts
      let t ← peek ts
      let u ← peek2 ts
      match t, u with
      | Token.ident _, Token.colon => do
        let l ← ident ts
        let _ ← advance ts
        let x ← expr ts n 0 false
        let d ← spanFrom ts s
        let a ← pure (mkI (InstrDesc.labelled l x.1) d)
        let c ← accept ts Token.comma
        if (!c) = true then pure (ForInStep.done (acc.push a))
        else pure (ForInStep.yield (acc.push a))
      | Token.tag, Token.colon => do
        let t ← advance ts
        let _ ← advance ts
        let x ← expr ts n 0 false
        let d ← spanFrom ts s
        let a ← pure (mkI (InstrDesc.labelled { desc := "tag", loc := t.loc } x.1) d)
        let c ← accept ts Token.comma
        if (!c) = true then pure (ForInStep.done (acc.push a))
        else pure (ForInStep.yield (acc.push a))
      | _, _ => do
        let x ← expr ts n 0 false
        let a ← pure x.1
        let c ← accept ts Token.comma
        if (!c) = true then pure (ForInStep.done (acc.push a))
        else pure (ForInStep.yield (acc.push a))

theorem argList_eq (ts : Array LToken) (n : Nat) : argList ts (n + 1) = (do
    let acc ← forIn (List.range' 0 (ts.size + 1)) (#[] : Acc) (alBody ts n)
    let _ ← expect ts .rparen "',' or ')'"
    pure acc.toList) := by
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  simp only [argList, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rfl

theorem frun_alBody_close {ts : Array LToken} {n a i : Nat} {acc : Acc} {r : List Token}
    (h : (KL ts).drop i = .rparen :: r) :
    frun (alBody ts n a acc) i = .ok (.done acc, i) := by
  simp only [alBody, frun_bind, frun_peek h, beq_self_eq_true, ↓reduceIte, frun_pure]

theorem frun_alBody_arg {ts : Array LToken} {n a i q q' : Nat} {acc : Acc} {t u : Token}
    {r : List Token} {e : Instr Loc} {k : Kind} {c : Bool}
    (h : (KL ts).drop i = t :: u :: r) (ht : t ≠ .rparen) (hu : u ≠ .colon)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q))
    (hc : frun (accept ts .comma) q = .ok (c, q')) :
    frun (alBody ts n a acc) i =
      .ok (if c then .yield (acc.push e) else .done (acc.push e), q') := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  have hnc : (t == Token.rparen) = false := by simpa using ht
  simp only [alBody, frun_bind, frun_peek h, hnc, Bool.false_eq_true, ↓reduceIte, hs,
    frun_peek2 h]
  split
  · exact absurd rfl hu
  · exact absurd rfl hu
  · simp only [frun_bind, he, frun_pure, hc]
    cases c <;> rfl

theorem argSeq_loop {ts : Array LToken} {n : Nat} :
    ∀ (es : List (Instr Loc)) (acc : Acc) (i j : Nat) (L : List Nat),
      ArgSeq ts n i es j → es.length ≤ L.length →
      ∃ acc', frun (forIn L acc (alBody ts n)) i = .ok (acc', j) ∧
        acc'.toList = acc.toList ++ es
  | [], _, _, _, _, h, _ => h.elim
  | [e], acc, i, j, a :: L, ⟨⟨t, u, r, h, ht, hu⟩, _, ⟨k, he⟩, ⟨r', hj⟩⟩, _ => by
    refine ⟨acc.push e, ?_, by simp⟩
    rw [frun_forIn_cons, frun_alBody_arg h ht hu he (frun_accept_no hj (by simp))]
    rfl
  | e :: e' :: es, acc, i, j, a :: L, ⟨⟨t, u, r, h, ht, hu⟩, q, _, ⟨k, he⟩, ⟨r', hq⟩, hs⟩,
      hl => by
    obtain ⟨acc', hrec, hacc⟩ :=
      argSeq_loop (e' :: es) (acc.push e) (q + 1) j L hs (by simp at hl ⊢; omega)
    refine ⟨acc', ?_, by rw [hacc]; simp⟩
    rw [frun_forIn_cons, frun_alBody_arg h ht hu he (frun_accept_yes hq)]
    exact hrec
  | _ :: _, _, _, _, [], _, hl => by simp at hl

theorem argSeq_len {ts : Array LToken} {n : Nat} :
    ∀ (es : List (Instr Loc)) (i j : Nat), ArgSeq ts n i es j →
      i + es.length ≤ j + 1 ∧ ∃ r, (KL ts).drop j = .rparen :: r
  | [], _, _, h => h.elim
  | [_], _, _, ⟨_, hij, _, hr⟩ => ⟨by simp; omega, hr⟩
  | _ :: e' :: es, _, j, ⟨_, q, hiq, _, _, hs⟩ => by
    obtain ⟨h1, h2⟩ := argSeq_len (e' :: es) (q + 1) j hs
    exact ⟨by simp at h1 ⊢; omega, h2⟩

/-- `argList` reads an empty argument list `)`. -/
theorem frun_argList_nil {ts : Array LToken} {n i : Nat} {r : List Token}
    (h : (KL ts).drop i = .rparen :: r) :
    frun (argList ts (n + 1)) i = .ok ([], i + 1) := by
  obtain ⟨_, hx⟩ := frun_expect (w := "',' or ')'") h
  rw [argList_eq]
  simp only [frun_bind, range_cons, frun_forIn_cons, frun_alBody_close h, hx, frun_pure]

/-- `argList` reads a non-empty run of plain arguments and its `)`. -/
theorem frun_argList {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)}
    (hs : ArgSeq ts n i es j) :
    frun (argList ts (n + 1)) i = .ok (es, j + 1) := by
  obtain ⟨hlen, r, hr⟩ := argSeq_len es i j hs
  have hsz : j < ts.size := by
    have := congrArg List.length hr
    simp only [List.length_drop, KL, List.length_map, Array.length_toList,
      List.length_cons] at this
    omega
  obtain ⟨acc, hl, hacc⟩ :=
    argSeq_loop es #[] i j (List.range' 0 (ts.size + 1)) hs (by simp; omega)
  obtain ⟨_, hx⟩ := frun_expect (w := "',' or ')'") hr
  rw [argList_eq]
  simp only [frun_bind, hl, hx, frun_pure]
  simp [hacc]

/-- One `exprTail` iteration at `(` reads a call, from any `argList` result. -/
theorem frun_etBody_call {ts : Array LToken} {n p s a i j : Nat} {st : St} {r : List Token}
    {args : List (Instr Loc)} (h : (KL ts).drop i = .lparen :: r)
    (ha : frun (argList ts n) (i + 1) = .ok (args, j)) :
    ∃ l, frun (etBody ts n p s a st) i = .ok (.yield (mkI (.call st.1 args) l, .call), j) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, had, _⟩ := frun_advance h
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s j
  refine ⟨l, ?_⟩
  simp only [etBody, frun_bind, hpk, htok, show binOpOf? Token.lparen = none from rfl, had, ha,
    hsp]
  rfl

/-- At level zero, an `exprTail` iteration at a `Stops` token ends the loop. -/
theorem frun_etBody_stops {ts : Array LToken} {n mp s a i : Nat} {st : St} {u : Token}
    {r : List Token} (h : (KL ts).drop i = u :: r) (hu : Stops 0 u) :
    frun (etBody ts n mp s a st) i = .ok (.done st, i) := by
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  rcases hu with hm | ⟨q, bb, hq, hlt⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [etBody, frun_bind, hpk, htok]; rfl
  · omega

/-- An identifier callee applied to arguments, then a level-zero stop, as a whole `expr`. -/
theorem frun_expr_call {ts : Array LToken} {n mp i j : Nat} {x : String} {u : Token}
    {r r' : List Token} {args : List (Instr Loc)}
    (h : (KL ts).drop i = .ident x :: .lparen :: r)
    (ha : frun (argList ts n) (i + 2) = .ok (args, j))
    (hj : (KL ts).drop j = u :: r') (hu : Stops 0 u) :
    ∃ l l', frun (expr ts (n + 2) mp false) i =
      .ok ((mkI (.call (mkI (.get ⟨x, l⟩) l) args) l', .call), j) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_param (n := n) h
    ⟨by simp, by simp, by simp⟩
  obtain ⟨l', hcall⟩ := frun_etBody_call (p := mp) (s := s) (a := 0)
    (st := (mkI (.get ⟨x, l⟩) l, .plain)) (fdrop_succ h) ha
  obtain ⟨m, hm⟩ : ∃ m, ts.size = m + 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList,
      List.length_cons] at this
    exact ⟨ts.size - 1, by omega⟩
  refine ⟨l, l', ?_⟩
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (mkI (.get ⟨x, l⟩) l, Kind.plain)
      (etBody ts n mp s)) (i + 1) = .ok ((mkI (.call (mkI (.get ⟨x, l⟩) l) args) l', .call), j) := by
    rw [hm, List.range'_succ, List.range'_succ, frun_forIn_cons, hcall]
    simp only
    rw [frun_forIn_cons, frun_etBody_stops hj hu]
  simp only [expr, frun_bind, hs, hop, exprTail_eq, hfor, frun_pure]

theorem relocInstrs_eq_map (l : Loc) : ∀ es : List (Instr Loc),
    relocInstrs l es = es.map (relocInstr l)
  | [] => by simp [relocInstrs]
  | e :: es => by simp [relocInstrs, relocInstrs_eq_map l es]

/-- An identifier read, then a level-zero stop, as a whole `expr`. -/
theorem frun_expr_ident {ts : Array LToken} {m mp i : Nat} {x : String} {v : Token}
    {r : List Token} (h : (KL ts).drop i = .ident x :: v :: r) (hv : IdentEnd v)
    (hs : Stops 0 v) :
    ∃ l, frun (expr ts (m + 2) mp false) i = .ok ((mkI (.get ⟨x, l⟩) l, .plain), i + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_param (n := m) h hv
  refine ⟨l, ?_⟩
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (mkI (.get ⟨x, l⟩) l, Kind.plain)
      (etBody ts m mp s)) (i + 1) = .ok ((mkI (.get ⟨x, l⟩) l, .plain), i + 1) := by
    rw [range_cons, frun_forIn_cons, frun_etBody_stops (fdrop_succ h) hs]
  simp only [expr, frun_bind, hs0, hop, exprTail_eq, hfor, frun_pure]

/-- Comma-separated identifier arguments, before `)`, form an `ArgSeq`. -/
theorem argSeq_idents {ts : Array LToken} {m : Nat} :
    ∀ (x : String) (xs : List String) (i : Nat) (r : List Token),
      (KL ts).drop i = identArgKinds (x :: xs) ++ .rparen :: r →
      ∃ es, ArgSeq ts (m + 2) i es (i + (identArgKinds (x :: xs)).length) ∧
        es.map (relocInstr Loc.dummy) =
          (x :: xs).map (fun y => Convert.mk (.get (Convert.ident y)))
  | x, [], i, r, h => by
    have h' : (KL ts).drop i = .ident x :: .rparen :: r := by simpa [identArgKinds] using h
    obtain ⟨l, he⟩ := frun_expr_ident (m := m) (mp := 0) h' ⟨by simp, by simp, by simp⟩
      (Or.inl (by simp))
    refine ⟨[mkI (.get ⟨x, l⟩) l], ⟨⟨_, _, _, h', by simp, by simp⟩, by simp [identArgKinds],
      ⟨_, by simpa [identArgKinds] using he⟩, ⟨r, by simpa [identArgKinds] using fdrop_succ h'⟩⟩,
      by simp; rfl⟩
  | x, y :: xs, i, r, h => by
    have h' : (KL ts).drop i =
        .ident x :: .comma :: (identArgKinds (y :: xs) ++ .rparen :: r) := by
      simpa [identArgKinds] using h
    obtain ⟨l, he⟩ := frun_expr_ident (m := m) (mp := 0) h' ⟨by simp, by simp, by simp⟩
      (Or.inl (by simp))
    obtain ⟨es, hs, hes⟩ := argSeq_idents y xs (i + 1 + 1) r (fdrop_succ (fdrop_succ h'))
    refine ⟨mkI (.get ⟨x, l⟩) l :: es, ?_, ?_⟩
    · obtain ⟨e', es', rfl⟩ : ∃ e' es', es = e' :: es' := by
        cases es with
        | nil => exact hs.elim
        | cons e' es' => exact ⟨e', es', rfl⟩
      refine ⟨⟨_, _, _, h', by simp, by simp⟩, i + 1, by omega, ⟨_, he⟩,
        ⟨_, fdrop_succ h'⟩, ?_⟩
      have : i + 1 + 1 + (identArgKinds (y :: xs)).length =
          i + (identArgKinds (x :: y :: xs)).length := by
        simp [identArgKinds]; omega
      rw [← this]; exact hs
    · simp only [List.map_cons, hes]; rfl

/-- **Call with identifier arguments**: `f(x, y, …)` then a level-zero stop. -/
theorem frun_expr_call_idents {ts : Array LToken} {m mp i : Nat} {f x : String}
    {xs : List String} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .ident f :: .lparen :: (identArgKinds (x :: xs) ++ .rparen :: u :: r))
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (m + 5) mp false) i =
        .ok ((e, .call), i + 2 + (identArgKinds (x :: xs)).length + 1) ∧
      relocInstr Loc.dummy e = Convert.mk (.call (Convert.mk (.get (Convert.ident f)))
        ((x :: xs).map (fun y => Convert.mk (.get (Convert.ident y))))) := by
  obtain ⟨es, hs, hes⟩ := argSeq_idents (ts := ts) (m := m) x xs (i + 2) (u :: r)
    (fdrop_succ (fdrop_succ h))
  have ha := frun_argList hs
  have hj : (KL ts).drop (i + 2 + (identArgKinds (x :: xs)).length + 1) = u :: r := by
    have := fdrop_add (l := identArgKinds (x :: xs) ++ [.rparen]) (r := u :: r)
      (by rw [fdrop_succ (fdrop_succ h)]; simp)
    simpa [Nat.add_assoc] using this
  obtain ⟨l, l', hx⟩ := frun_expr_call (mp := mp) h ha hj hu
  refine ⟨_, hx, ?_⟩
  simp only [relocInstr, relocDesc, mkI, Convert.mk, Instr.ofDesc, relocHints,
    relocInstrs_eq_map, hes]
  rfl

/-- **Call without arguments**: `f()` then a level-zero stop. -/
theorem frun_expr_call_nil {ts : Array LToken} {m mp i : Nat} {f : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = .ident f :: .lparen :: .rparen :: u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (m + 3) mp false) i = .ok ((e, .call), i + 3) ∧
      relocInstr Loc.dummy e = Convert.mk (.call (Convert.mk (.get (Convert.ident f))) []) := by
  have ha := frun_argList_nil (n := m) (fdrop_succ (fdrop_succ h))
  obtain ⟨l, l', hx⟩ := frun_expr_call (mp := mp) h ha (fdrop_succ (fdrop_succ (fdrop_succ h))) hu
  exact ⟨_, hx, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ArgListParse

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: statement-list cursors

* `frun_stmtList_seq`: production `stmtList` reads a whole `StmtSeq` before `}`.
* `frun_statement_ident`, `frun_statement_lit`: production `statement` reads a plain
  expression statement from any `expr` result of kind `.plain` or `.call`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

abbrev SState := Array RawStmt × Array (Loc × HintSetter) × Bool

theorem go_plain : ∀ (es acc : List (Instr Loc)),
    processStmts.go (es.map RawStmt.plain) acc = .ok (acc.reverse ++ es)
  | [], acc => by simp [processStmts.go]
  | e :: es, acc => by simp [processStmts.go, go_plain es (e :: acc)]

theorem processStmts_plain (es : List (Instr Loc)) :
    processStmts (es.map RawStmt.plain) = .ok es := by
  unfold processStmts
  rw [List.filter_eq_self.mpr]
  · simpa using go_plain es []
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨e, _, rfl⟩ := ha
    rfl

theorem stmtSeq_len {ts : Array LToken} {n : Nat} :
    ∀ (es : List (Instr Loc)) (i j : Nat), StmtSeq ts n i es j → i + es.length ≤ j
  | [], _, _, h => by simp only [StmtSeq] at h; subst h; simp
  | _ :: es, _, j, ⟨_, _, q, _, _, hiq, _, _, hs⟩ => by
    have := stmtSeq_len es (q + 1) j hs
    simp; omega

/-- The `stmtList` loop over a `StmtSeq`, for any loop body with the production steps. -/
theorem stmt_loop {ts : Array LToken} {n : Nat} (f : Nat → SState → P (ForInStep SState))
    (hdone : ∀ a (st : SState) i, st.2.2 = true → frun (f a st) i = .ok (.done st, i))
    (hstmt : ∀ a raw i e q t r r', (KL ts).drop i = t :: r → StmtHead t →
      frun (statement ts n) i = .ok (e, q) → (KL ts).drop q = .semi :: r' →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw.push (.plain e), #[], false), q + 1))
    (hend : ∀ a raw i r, (KL ts).drop i = .rbrace :: r →
      frun (f a (raw, #[], false)) i = .ok (.yield (raw, #[], true), i)) :
    ∀ (es : List (Instr Loc)) (raw : Array RawStmt) (i j : Nat) (L : List Nat) (r : List Token),
      StmtSeq ts n i es j → (KL ts).drop j = .rbrace :: r → es.length + 2 ≤ L.length →
      frun (forIn L ((raw, #[], false) : SState) f) i =
        .ok ((raw ++ (es.map RawStmt.plain).toArray, #[], true), j)
  | [], raw, i, j, a :: b :: L, r, hs, hr, _ => by
    simp only [StmtSeq] at hs; subst hs
    rw [frun_forIn_cons, hend a raw j r hr]
    simp only
    rw [frun_forIn_cons, hdone b _ j rfl]
    simp
  | e :: es, raw, i, j, a :: L, r, ⟨t, r0, q, hd, hh, _, he, ⟨r', hq⟩, hs⟩, hr, hl => by
    rw [frun_forIn_cons, hstmt a raw i e q t r0 r' hd hh he hq]
    simp only
    rw [stmt_loop f hdone hstmt hend es (raw.push (.plain e)) (q + 1) j L r hs hr
      (by simp at hl ⊢; omega)]
    simp
  | [], _, _, _, [], _, _, _, hl => by simp at hl
  | [], _, _, _, [_], _, _, _, hl => by simp at hl
  | _ :: _, _, _, _, [], _, _, _, hl => by simp at hl

/-- **Statement list**: production `stmtList` reads a whole `StmtSeq` before `}`. -/
theorem frun_stmtList_seq {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)}
    {r : List Token} (hs : StmtSeq ts n i es j) (hr : (KL ts).drop j = .rbrace :: r) :
    frun (stmtList ts (n + 1)) i = .ok (es, j) := by
  have hlen := stmtSeq_len es i j hs
  have hsz : j < ts.size := by
    have := congrArg List.length hr
    simp only [List.length_drop, KL, List.length_map, Array.length_toList,
      List.length_cons] at this
    omega
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  simp only [stmtList, frun_bind, Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [stmt_loop _ ?_ ?_ ?_ es #[] i j _ r hs hr (by simp; omega)]
  · simp [liftE, processStmts_plain, frun_pure]
  · intro a ⟨r1, r2, r3⟩ i' hst
    simp only at hst
    subst hst
    simp only [↓reduceIte, frun_pure]
  · intro a raw i' e q t r0 r' hd hh he hq
    obtain ⟨hns, hnh, hnb, hse⟩ := hh
    have h1 : (t == Token.semi) = false := by simpa using hns
    have h2 : (t == Token.sharp) = false := by simpa using hnh
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd, h1, hnb, h2, hse, he,
      frun_accept_yes hq, Bool.not_true, Array.isEmpty_empty, frun_pure]
  · intro a raw i' r0 hd
    simp only [Bool.false_eq_true, ↓reduceIte, frun_bind, frun_peek hd]
    rfl

/-- A plain expression statement with an identifier head that is not an assignment. -/
theorem frun_statement_ident {ts : Array LToken} {n i q : Nat} {x : String} {u : Token}
    {r : List Token} {e : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .ident x :: u :: r) (hu : u ≠ .equal) (hc : compoundOp? u = none)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call) :
    frun (statement ts (n + 2)) i = .ok (e, q) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  have hp2 := frun_peek2 h
  have hpl : frun (plainStatement ts (n + 1)) i = .ok (e, q) := by
    rcases hk with rfl | rfl <;> simp only [plainStatement, frun_bind, he, frun_pure]
  simp only [statement, frun_bind, hs, hpk, htok, hp2]
  split
  · rename_i heq; rw [hc] at heq; cases heq
  · exact hpl

/-- A plain expression statement with a literal or parenthesized head. -/
theorem frun_statement_lit {ts : Array LToken} {n i q : Nat} {t : Token} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = t :: r) (ht : LitHead t)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call) :
    frun (statement ts (n + 2)) i = .ok (e, q) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨u, hp2⟩ : ∃ u, frun (peek2 ts) i = .ok (u, i) := by
    obtain ⟨lt2, h2⟩ := frun_peekAt_any ts 1 i
    exact ⟨lt2.tok, by simp only [peek2, frun_bind, h2, frun_pure]⟩
  have hpl : frun (plainStatement ts (n + 1)) i = .ok (e, q) := by
    rcases hk with rfl | rfl <;> simp only [plainStatement, frun_bind, he, frun_pure]
  rcases ht with rfl | rfl | rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
  · simp only [statement, frun_bind, hs, hpk, htok, hp2, hpl]

/-- A local assignment `x = e`, from any `expr` result for `e`. -/
theorem frun_statement_set {ts : Array LToken} {n i q : Nat} {x : String} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = .ident x :: .equal :: r)
    (he : frun (expr ts n 0 false) (i + 2) = .ok ((e, k), q)) :
    ∃ l l', frun (statement ts (n + 1)) i = .ok (mkI (.set ⟨x, l⟩ none e) l', q) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨l, hi⟩ := frun_ident h
  obtain ⟨_, ha, _⟩ := frun_advance (fdrop_succ h)
  obtain ⟨l', hsp⟩ := frun_spanFrom ts s q
  refine ⟨l, l', ?_⟩
  simp only [statement, frun_bind, hs, hpk, htok, frun_peek2 h, hi, ha, he, hsp, frun_pure]

theorem stmtHead_ident (x : String) : StmtHead (.ident x) :=
  ⟨by simp, by simp, rfl, rfl⟩

theorem stmtHead_lit {t : Token} (ht : LitHead t) : StmtHead t := by
  rcases ht with rfl | rfl | rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    exact ⟨by simp, by simp, rfl, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse

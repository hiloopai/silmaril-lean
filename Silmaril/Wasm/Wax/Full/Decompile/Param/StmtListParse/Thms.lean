module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtListParse

/-! # Statement-list cursors for production `Parse`

These are cursor lemmas over production `Parse.stmtList` and `Parse.statement`. Each holds at any
cursor, for any suffix and any token locations, under an explicit fuel bound.

* `stmtList_seq`: `stmtList` reads a whole `StmtSeq` (any number of `;`-terminated statements)
  before `}`, returning exactly its statements.
* `statement_ident`, `statement_lit`: a plain expression statement, from any `expr` result of
  kind `.plain` or `.call`. Examples are calls `f(…)` (`ArgListParse.expr_call`) and literal or
  ascribed bodies.
* `statement_set`: a local assignment `x = e`, from any `expr` result for `e`.
* `stmtSeq_nil` and the `stmtSeq_cons_*` constructors build a `StmtSeq` from these, so a block
  body is assembled from expression cursors.

The `stmtList` call returns before `}`; the enclosing braced block consumes it. This is parsing
only. It makes no claim about lowering, elaboration or a module round trip.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **Statement list**: production `stmtList` reads a whole `StmtSeq` before `}`. -/
theorem stmtList_seq {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)}
    {r : List Token} (hs : StmtSeq ts n i es j) (hr : (KL ts).drop j = .rbrace :: r) :
    frun (stmtList ts (n + 1)) i = .ok (es, j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_stmtList_seq hs hr

/-- A plain expression statement with an identifier head that is not an assignment. -/
theorem statement_ident {ts : Array LToken} {n i q : Nat} {x : String} {u : Token}
    {r : List Token} {e : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .ident x :: u :: r) (hu : u ≠ .equal) (hc : compoundOp? u = none)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call) :
    frun (statement ts (n + 2)) i = .ok (e, q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_ident h hu hc he hk

/-- A plain expression statement with a literal or parenthesized head. -/
theorem statement_lit {ts : Array LToken} {n i q : Nat} {t : Token} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = t :: r) (ht : LitHead t)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call) :
    frun (statement ts (n + 2)) i = .ok (e, q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_lit h ht he hk

/-- A local assignment `x = e`, from any `expr` result for `e`. -/
theorem statement_set {ts : Array LToken} {n i q : Nat} {x : String} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = .ident x :: .equal :: r)
    (he : frun (expr ts n 0 false) (i + 2) = .ok ((e, k), q)) :
    ∃ l l', frun (statement ts (n + 1)) i = .ok (mkI (.set ⟨x, l⟩ none e) l', q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_set h he

theorem stmtSeq_nil {ts : Array LToken} {n i : Nat} : StmtSeq ts n i [] i := rfl

/-- Prepend an identifier-headed expression statement `e;` (for example a call). -/
theorem stmtSeq_cons_ident {ts : Array LToken} {n i q j : Nat} {x : String} {u : Token}
    {r r' : List Token} {e : Instr Loc} {k : Kind} {es : List (Instr Loc)}
    (h : (KL ts).drop i = .ident x :: u :: r) (hu : u ≠ .equal) (hc : compoundOp? u = none)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call)
    (hiq : i < q) (hq : (KL ts).drop q = .semi :: r') (hs : StmtSeq ts (n + 2) (q + 1) es j) :
    StmtSeq ts (n + 2) i (e :: es) j :=
  ⟨_, _, q, h, Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_ident x, hiq,
    statement_ident h hu hc he hk, ⟨r', hq⟩, hs⟩

/-- Prepend a literal- or parenthesis-headed expression statement `e;`. -/
theorem stmtSeq_cons_lit {ts : Array LToken} {n i q j : Nat} {t : Token}
    {r r' : List Token} {e : Instr Loc} {k : Kind} {es : List (Instr Loc)}
    (h : (KL ts).drop i = t :: r) (ht : LitHead t)
    (he : frun (expr ts n 0 false) i = .ok ((e, k), q)) (hk : k = .plain ∨ k = .call)
    (hiq : i < q) (hq : (KL ts).drop q = .semi :: r') (hs : StmtSeq ts (n + 2) (q + 1) es j) :
    StmtSeq ts (n + 2) i (e :: es) j :=
  ⟨_, _, q, h, Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_lit ht, hiq,
    statement_lit h ht he hk, ⟨r', hq⟩, hs⟩

/-- Prepend a local assignment `x = e;`. -/
theorem stmtSeq_cons_set {ts : Array LToken} {n i q j : Nat} {x : String}
    {r r' : List Token} {e : Instr Loc} {k : Kind} {es : List (Instr Loc)}
    (h : (KL ts).drop i = .ident x :: .equal :: r)
    (he : frun (expr ts n 0 false) (i + 2) = .ok ((e, k), q))
    (hiq : i < q) (hq : (KL ts).drop q = .semi :: r') (hs : StmtSeq ts (n + 1) (q + 1) es j) :
    ∃ l l', StmtSeq ts (n + 1) i (mkI (.set ⟨x, l⟩ none e) l' :: es) j := by
  obtain ⟨l, l', hst⟩ := statement_set h he
  exact ⟨l, l', _, _, q, h, Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_ident x,
    hiq, hst, ⟨r', hq⟩, hs⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

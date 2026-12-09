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
* Keyword statements: `statement_nop`, `statement_unreachable`, `statement_return`,
  `statement_return_none`, `statement_let`, `statement_let_typed`, `statement_let_decl`, and
  `statement_compound` (`x op= e`).
* `stmtSeq_nil`, the generic `stmtSeq_cons`, and the `stmtSeq_cons_*` shortcuts build a
  `StmtSeq` from these, so a block body is assembled from expression cursors.

**Fuel.** `stmtList ts (n + 1)` reads statements with `statement ts n`. `statement ts (n + 1)`
reads a keyword statement's nested expression with `expr ts n`. A plain expression statement
goes through `plainStatement`, so `statement ts (n + 2)` reads it with `expr ts n`. The fuel is
always an explicit argument. The module theorems instantiate it, and a `StmtSeq` hypothesis
there is stated for every fuel from some minimum.

This does not cover block instructions (`stmtList`'s separate branch), `#` hints and `#[if]`
groups, or the keyword statements `br`, `br_table`, `throw`, `throw_ref`, `become` and
`let (…)` patterns.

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

/-! ## Keyword statements -/

/-- Prepend any statement `e;` with a `StmtHead` first token. -/
theorem stmtSeq_cons {ts : Array LToken} {n i q j : Nat} {t : Token} {r r' : List Token}
    {e : Instr Loc} {es : List (Instr Loc)} (h : (KL ts).drop i = t :: r) (ht : StmtHead t)
    (hiq : i < q) (he : frun (statement ts n) i = .ok (e, q))
    (hq : (KL ts).drop q = .semi :: r') (hs : StmtSeq ts n (q + 1) es j) :
    StmtSeq ts n i (e :: es) j :=
  ⟨t, r, q, h, ht, hiq, he, ⟨r', hq⟩, hs⟩

theorem stmtHead_nop : StmtHead .nop := Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_nop
theorem stmtHead_unreachable : StmtHead .unreachable := Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_unreachable
theorem stmtHead_return : StmtHead .return_ := Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_return
theorem stmtHead_let : StmtHead .let_ := Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_let
theorem stmtHead_ident (x : String) : StmtHead (.ident x) := Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_ident x

theorem statement_nop {ts : Array LToken} {n i : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .nop :: u :: r) :
    ∃ l, frun (statement ts (n + 1)) i = .ok (mkI .nop l, i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_nop h

theorem statement_unreachable {ts : Array LToken} {n i : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .unreachable :: u :: r) :
    ∃ l, frun (statement ts (n + 1)) i = .ok (mkI .unreachable l, i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_unreachable h

/-- `return e`, from any `expr` result for `e`. -/
theorem statement_return {ts : Array LToken} {n i q : Nat} {u : Token} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = .return_ :: u :: r) (hu : startsExpr u = true)
    (he : frun (expr ts n 0 false) (i + 1) = .ok ((e, k), q)) :
    ∃ l, frun (statement ts (n + 1)) i = .ok (mkI (.return_ (some e)) l, q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_return h hu he

/-- A bare `return`, before a token that cannot start an expression (such as `;`). -/
theorem statement_return_none {ts : Array LToken} {n i : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = .return_ :: u :: r) (hu : startsExpr u = false) :
    ∃ l, frun (statement ts (n + 1)) i = .ok (mkI (.return_ none) l, i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_return_none h hu

/-- `let x = e`, from any `expr` result for `e`. -/
theorem statement_let {ts : Array LToken} {n i q : Nat} {x : String} {r : List Token}
    {e : Instr Loc} {k : Kind} (h : (KL ts).drop i = .let_ :: .ident x :: .equal :: r)
    (he : frun (expr ts n 0 false) (i + 3) = .ok ((e, k), q)) :
    ∃ l l', frun (statement ts (n + 1)) i =
      .ok (mkI (.let_ [(some ⟨x, l⟩, none)] (some e)) l', q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_let h he

/-- `let x: T = e`, from any `expr` result for `e`. -/
theorem statement_let_typed {ts : Array LToken} {n i q : Nat} {x : String} {T : SType}
    {r : List Token} {e : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .let_ :: .ident x :: .colon :: .ident T.name :: .equal :: r)
    (he : frun (expr ts n 0 false) (i + 5) = .ok ((e, k), q)) :
    ∃ l l', frun (statement ts (n + 1)) i =
      .ok (mkI (.let_ [(some ⟨x, l⟩, some T.full)] (some e)) l', q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_let_typed h he

/-- `let x: T` without an initializer, before any token other than `=` (such as `;`). -/
theorem statement_let_decl {ts : Array LToken} {n i : Nat} {x : String} {T : SType}
    {u : Token} {r : List Token}
    (h : (KL ts).drop i = .let_ :: .ident x :: .colon :: .ident T.name :: u :: r)
    (hu : u ≠ .equal) :
    ∃ l l', frun (statement ts (n + 1)) i =
      .ok (mkI (.let_ [(some ⟨x, l⟩, some T.full)] none) l', i + 4) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_let_decl h hu

/-- A compound assignment `x op= e`, from any `expr` result for `e`. -/
theorem statement_compound {ts : Array LToken} {n i q : Nat} {x : String} {t2 : Token}
    {op : BinOp} {r : List Token} {e : Instr Loc} {k : Kind}
    (h : (KL ts).drop i = .ident x :: t2 :: r) (hc : compoundOp? t2 = some op)
    (he : frun (expr ts n 0 false) (i + 2) = .ok ((e, k), q)) :
    ∃ l lo l', frun (statement ts (n + 1)) i =
      .ok (mkI (.set ⟨x, l⟩ (some ⟨op, lo⟩) e) l', q) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.frun_statement_compound h hc he

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

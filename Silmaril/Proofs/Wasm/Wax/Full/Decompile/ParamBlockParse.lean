module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the production `do` block cursor

* `frun_bracedBlock`: `{`, any `stmtList` result, then `}`.
* `frun_blockInstr_do`: the unlabeled `do { … }` block without a block type, from any `stmtList`
  result for its body.
* `frun_blockInstr_do_seq`: the same, with a `StmtSeq` body.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- **A braced block**: `{`, then a production `stmtList` result ending at `}`, then `}`. -/
theorem frun_bracedBlock {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 1) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ l, frun (bracedBlock ts (n + 1)) i = .ok (⟨es, l⟩, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨_, he1⟩ := frun_expect (w := "a block") h
  obtain ⟨_, he2⟩ := frun_expect (w := "'}'") hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  exact ⟨l, by simp only [bracedBlock, frun_bind, hs0, he1, hs, he2, hsp, frun_pure]⟩

/-- **The unlabeled `do` block without a block type**: `do`, then a braced block whose body is a
production `stmtList` result. -/
theorem frun_blockInstr_do {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 2) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h1 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.do_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType Token.lbrace = false by decide, hb, hsp]

/-- The same, with a `StmtSeq` body. -/
theorem frun_blockInstr_do_seq {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 2) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) :=
  frun_blockInstr_do (n := n + 1) h (stmtList_seq hs hr) hr

/-! ## Typed `do` with a value-type block type -/

/-- A value-type block type `T`: production `blockType` reads it as `{params := [], results := [T]}`.
-/
theorem frun_blockType_val {ts : Array LToken} {i : Nat} {T : SType} {r : List Token}
    (h : (KL ts).drop i = .ident T.name :: r) :
    frun (blockType ts) i = .ok ({ params := [], results := [T.full] }, i + 1) := by
  simp only [blockType, frun_bind, frun_peek h,
    show (Token.ident T.name == Token.lparen) = false by simp, Bool.false_eq_true, ↓reduceIte,
    frun_valType h, frun_pure]

/-- **The unlabeled typed `do` block** `do T { body }`, with a single value-type block type,
from any production `stmtList` result for the body. -/
theorem frun_blockInstr_do_typed {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 3) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h2 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.do_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType (Token.ident T.name) = true from rfl,
    frun_blockType_val h1, hb, hsp]

/-- The same, with a `StmtSeq` body. -/
theorem frun_blockInstr_do_typed_seq {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 3) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) :=
  frun_blockInstr_do_typed (n := n + 1) h (stmtList_seq hs hr) hr

/-! ## Typed `if/else` -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse in
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse in
/-- `exprTail` stops at `=>`, at any minimum level: `=>` is neither an operator nor a postfix. -/
theorem frun_exprTail_fatarrow {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc}
    {k : Kind} {r : List Token} (h : (KL ts).drop i = .fatarrow :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = .fatarrow :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    simp only [etBody, frun_bind, hpk, htok]
    rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons, frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

/-- **The unlabeled typed `if c => T { a } else { b }`**: production `blockInstr` from any `expr`
result for the condition ending at `=>`, a value-type block type, and any `stmtList` results for
the two bodies. -/
theorem frun_blockInstr_if_typed {ts : Array LToken} {i q j₁ j₂ n : Nat} {T : SType}
    {c : Instr Loc} {k : Kind} {es₁ es₂ : List (Instr Loc)} {r₀ r₁ r₂ r : List Token}
    (h : (KL ts).drop i = .if_ :: r₀)
    (hc : frun (expr ts (n + 1) 0 false) (i + 1) = .ok ((c, k), q))
    (hq : (KL ts).drop q = .fatarrow :: .ident T.name :: .lbrace :: r₁)
    (hs₁ : frun (stmtList ts n) (q + 3) = .ok (es₁, j₁))
    (hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace :: r₂)
    (hs₂ : frun (stmtList ts n) (j₁ + 3) = .ok (es₂, j₂))
    (hr₂ : (KL ts).drop j₂ = .rbrace :: r) :
    ∃ l₁ l₂ l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.if_ none { params := [], results := [T.full] } c ⟨es₁, l₁⟩
        (some ⟨es₂, l₂⟩)) l, j₂ + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have hq1 := fdrop_succ hq
  have hq2 := fdrop_succ hq1
  have hb1 : (KL ts).drop (q + 1 + 1) = .lbrace :: r₁ := hq2
  obtain ⟨l₁, hbr₁⟩ := frun_bracedBlock (n := n) hb1 hs₁ hr₁
  have he1 := fdrop_succ hr₁
  have he2 := fdrop_succ he1
  obtain ⟨l₂, hbr₂⟩ := frun_bracedBlock (n := n) he2 hs₂ hr₂
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j₂ + 1)
  refine ⟨l₁, l₂, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h,
    show (Token.if_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, hc, frun_accept_yes hq, frun_blockType_val hq1, hbr₁,
    frun_accept_yes he1, frun_map, hbr₂, hsp]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse in
/-- An identifier condition before `=>`, as a whole `expr`. -/
theorem frun_expr_ident_fatarrow {ts : Array LToken} {i m mp : Nat} {x : String} {r : List Token}
    (h : (KL ts).drop i = .ident x :: .fatarrow :: r) :
    ∃ l, frun (expr ts (m + 2) mp false) i = .ok ((mkI (.get ⟨x, l⟩) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_param (n := m) h ⟨by simp, by simp, by simp⟩
  exact ⟨l, by simp only [expr, frun_bind, hs, hop, frun_exprTail_fatarrow (fdrop_succ h)]⟩

/-- **`if x => T { a } else { b }`** with an identifier condition and `StmtSeq` bodies. -/
theorem frun_blockInstr_if_ident_seq {ts : Array LToken} {i j₁ j₂ m : Nat} {T : SType}
    {x : String} {es₁ es₂ : List (Instr Loc)} {r₁ r₂ r : List Token}
    (h : (KL ts).drop i = .if_ :: .ident x :: .fatarrow :: .ident T.name :: .lbrace :: r₁)
    (hs₁ : StmtSeq ts m (i + 5) es₁ j₁)
    (hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace :: r₂)
    (hs₂ : StmtSeq ts m (j₁ + 3) es₂ j₂) (hr₂ : (KL ts).drop j₂ = .rbrace :: r) :
    ∃ lx l₁ l₂ l, frun (blockInstr ts (m + 3)) i =
      .ok (mkI (.if_ none { params := [], results := [T.full] } (mkI (.get ⟨x, lx⟩) lx)
        ⟨es₁, l₁⟩ (some ⟨es₂, l₂⟩)) l, j₂ + 1) := by
  have h1 := fdrop_succ h
  obtain ⟨lx, hc⟩ := frun_expr_ident_fatarrow (m := m) (mp := 0) h1
  have hq := fdrop_succ h1
  obtain ⟨l₁, l₂, l, hif⟩ := frun_blockInstr_if_typed (n := m + 1) h hc hq
    (by simpa using stmtList_seq hs₁ hr₁) hr₁ (stmtList_seq hs₂ hr₂) hr₂
  exact ⟨lx, l₁, l₂, l, hif⟩

/-! ## `loop`, and `if` without `else` -/

/-- **The unlabeled untyped `loop { body }`**, from any `stmtList` result for the body. -/
theorem frun_blockInstr_loop {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .loop :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 2) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h1 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.loop == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType Token.lbrace = false by decide, hb, hsp]

/-- **The unlabeled typed `loop T { body }`**, with a single value-type block type. -/
theorem frun_blockInstr_loop_typed {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .loop :: .ident T.name :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 3) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) h2 hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h, frun_peek h1,
    show (Token.loop == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, show startsBlockType (Token.ident T.name) = true from rfl,
    frun_blockType_val h1, hb, hsp]

/-- **The unlabeled untyped `if c { a }` without `else`**: from any `expr` result for the
condition ending at `{`, any `stmtList` result for the body, and a token after `}` that is not
`else`. The block type is `{[] → []}` and the `else` branch is `none`. This is a parser fact
only; it makes no claim about result-bearing `if` without `else`. -/
theorem frun_blockInstr_if_noelse {ts : Array LToken} {i q j n : Nat} {c : Instr Loc} {k : Kind}
    {es : List (Instr Loc)} {u : Token} {r₀ r₁ r : List Token}
    (h : (KL ts).drop i = .if_ :: r₀)
    (hc : frun (expr ts (n + 1) 0 false) (i + 1) = .ok ((c, k), q))
    (hq : (KL ts).drop q = .lbrace :: r₁)
    (hs : frun (stmtList ts n) (q + 1) = .ok (es, j))
    (hr : (KL ts).drop j = .rbrace :: u :: r) (hu : u ≠ .else_) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.if_ none { params := [], results := [] } c ⟨es, lb⟩ none) l, j + 1) := by
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨_, ha, _⟩ := frun_advance h
  obtain ⟨lb, hb⟩ := frun_bracedBlock (n := n) hq hs hr
  obtain ⟨l, hsp⟩ := frun_spanFrom ts s (j + 1)
  refine ⟨lb, l, ?_⟩
  simp only [blockInstr, frun_bind, hs0, frun_peek h,
    show (Token.if_ == Token.quote) = false by decide, Bool.false_eq_true, ↓reduceIte, frun_pure,
    hpk, htok, ha, hc, frun_accept_no (u := .fatarrow) hq (by simp), hb,
    frun_accept_no (u := .else_) (fdrop_succ hr) hu, hsp]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse in
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse in
/-- `exprTail` stops at `{`, at any minimum level: `{` is neither an operator nor a postfix. -/
theorem frun_exprTail_lbrace {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc}
    {k : Kind} {r : List Token} (h : (KL ts).drop i = .lbrace :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) := by
  have hstop : ∀ j (st : St) i', (KL ts).drop i' = .lbrace :: r →
      frun (etBody ts n mp s j st) i' = .ok (.done st, i') := by
    intro j st i' hd
    obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) hd rfl
    simp only [etBody, frun_bind, hpk, htok]
    rfl
  rw [exprTail_eq]
  have hfor : frun (forIn (List.range' 0 (ts.size + 1)) (lhs, k) (etBody ts n mp s)) i =
      .ok ((lhs, k), i) := by
    rw [range_cons, frun_forIn_cons, hstop 0 (lhs, k) i (by simpa using h)]
  simp only [frun_bind, hfor, frun_pure]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeParse in
/-- **`if x { a }` without `else`**, with an identifier condition and a `StmtSeq` body. -/
theorem frun_blockInstr_if_noelse_ident_seq {ts : Array LToken} {i j m : Nat} {x : String}
    {es : List (Instr Loc)} {u : Token} {r₁ r : List Token}
    (h : (KL ts).drop i = .if_ :: .ident x :: .lbrace :: r₁)
    (hs : StmtSeq ts m (i + 3) es j) (hr : (KL ts).drop j = .rbrace :: u :: r)
    (hu : u ≠ .else_) :
    ∃ lx lb l, frun (blockInstr ts (m + 3)) i =
      .ok (mkI (.if_ none { params := [], results := [] } (mkI (.get ⟨x, lx⟩) lx) ⟨es, lb⟩ none)
        l, j + 1) := by
  have h1 := fdrop_succ h
  obtain ⟨s, hs0⟩ := frun_startPos ts (i + 1)
  obtain ⟨lx, hop⟩ := frun_operand_param (n := m) h1 ⟨by simp, by simp, by simp⟩
  have hc : frun (expr ts (m + 2) 0 false) (i + 1) =
      .ok ((mkI (.get ⟨x, lx⟩) lx, .plain), i + 1 + 1) := by
    simp only [expr, frun_bind, hs0, hop, frun_exprTail_lbrace (fdrop_succ h1)]
  obtain ⟨lb, l, hif⟩ := frun_blockInstr_if_noelse (n := m + 1) h hc (fdrop_succ h1)
    (stmtList_seq hs hr) hr hu
  exact ⟨lx, lb, l, hif⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse

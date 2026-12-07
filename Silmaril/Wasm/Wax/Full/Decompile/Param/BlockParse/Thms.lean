module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockParse

/-! # The production `do` block cursor (stage 1 of `blockInstr`)

These are exact cursor lemmas for production `Parse.bracedBlock` and for the unlabeled `do` arm
of `Parse.blockInstr`, with no block type:
* `bracedBlock_of`: `{`, any production `stmtList` result ending at `}`, then `}`.
* `blockInstr_do`: `do { body }` gives `.block none {params := [], results := []} ⟨es, _⟩`,
  from **any** production `stmtList` result `es` for its body. So once the `stmtList`
  block-instruction branch is proved, nested blocks compose through this same lemma.
* `blockInstr_do_seq`: the same, with a `StmtSeq` body (plain and keyword statements, each with
  its `;`).
* `blockType_val`, `blockInstr_do_typed`, `blockInstr_do_typed_seq`: the typed `do T { body }`
  with a single value-type block type (`.ident T.name`). This is the decompiler's spelling of
  `ETree.block`, e.g. `do i32 { … }`.
* `exprTail_fatarrow`, `blockInstr_if_typed`, `blockInstr_if_ident_seq`: the typed
  `if c => T { a } else { b }`. This is the decompiler's spelling of `ETree.ite`.
  * The condition is any `expr` result ending at `=>`. `exprTail` stops at `=>` at every level.
  * The block type is a single value type.
  * Each body is any `stmtList` result.
  * `blockInstr_if_ident_seq` is the instance with an identifier condition and `StmtSeq` bodies.
* `blockInstr_loop`, `blockInstr_loop_typed`: `loop { body }` and `loop T { body }`, the same
  shape as `do`.
* `exprTail_lbrace`, `blockInstr_if_noelse`, `blockInstr_if_noelse_ident_seq`: the untyped
  `if c { a }` without `else`.
  * The condition is any `expr` result ending at `{`.
  * The token after `}` must not be `else`; otherwise production reads a two-armed `if`. End of
    input is covered: production `lex` ends every token array with `.eof`, so there the
    follower is `u = .eof`. A token array with no token after `}` cannot come from `lex`, and is
    out of scope.
  * The block type is `{[] → []}` and the `else` branch is `none`.
  * This is a parser fact only. The result-bearing `if` without `else` (`if c => T { a }`) is
    deliberately left out, so nothing here suggests it is valid.

Fuel: `blockInstr ts (n + 2)` reads its body with `stmtList ts n`, through `bracedBlock (n + 1)`.
The cursor, token locations and everything after `}` are arbitrary: `blockInstr` does not look
past the closing brace.

Staged separately and not covered here:
* labels `'l: do` and the other block types (`do (…) -> … {`, `do &… {`);
* `while`, `try`, the typed `if` without `else`, and `if` with another block type;
* the `stmtList` block-instruction branch (a block as a statement, with or without a following
  `;`), and so the recursive composition of statement runs containing blocks.

This is parsing only. There is no change to parser behavior and no typing claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse

/-- **A braced block**: `{`, a production `stmtList` result ending at `}`, then `}`. -/
theorem bracedBlock_of {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 1) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ l, frun (bracedBlock ts (n + 1)) i = .ok (⟨es, l⟩, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_bracedBlock h hs hr

/-- **`do { body }`**, unlabeled and without a block type, from any production `stmtList` result
for the body. -/
theorem blockInstr_do {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 2) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_do h hs hr

/-- **`do { body }`** with a `StmtSeq` body. -/
theorem blockInstr_do_seq {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .do_ :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 2) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_do_seq h hs hr

/-- A value-type block type `T`. -/
theorem blockType_val {ts : Array LToken} {i : Nat} {T : SType} {r : List Token}
    (h : (KL ts).drop i = .ident T.name :: r) :
    frun (blockType ts) i = .ok ({ params := [], results := [T.full] }, i + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockType_val h

/-- **`do T { body }`**, unlabeled, with a single value-type block type, from any production
`stmtList` result for the body. -/
theorem blockInstr_do_typed {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 3) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_do_typed h hs hr

/-- **`do T { body }`** with a `StmtSeq` body. -/
theorem blockInstr_do_typed_seq {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .do_ :: .ident T.name :: .lbrace :: r₀)
    (hs : StmtSeq ts n (i + 3) es j) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 3)) i =
      .ok (mkI (.block none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_do_typed_seq h hs hr

/-- `exprTail` stops at `=>`, at any minimum level. -/
theorem exprTail_fatarrow {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc} {k : Kind}
    {r : List Token} (h : (KL ts).drop i = .fatarrow :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_exprTail_fatarrow h

/-- **`if c => T { a } else { b }`**, unlabeled, with a single value-type block type, from any
`expr` result for the condition ending at `=>` and any `stmtList` results for the bodies. -/
theorem blockInstr_if_typed {ts : Array LToken} {i q j₁ j₂ n : Nat} {T : SType}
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
        (some ⟨es₂, l₂⟩)) l, j₂ + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_if_typed h hc hq hs₁ hr₁ hs₂ hr₂

/-- **`if x => T { a } else { b }`** with an identifier condition and `StmtSeq` bodies. -/
theorem blockInstr_if_ident_seq {ts : Array LToken} {i j₁ j₂ m : Nat} {T : SType}
    {x : String} {es₁ es₂ : List (Instr Loc)} {r₁ r₂ r : List Token}
    (h : (KL ts).drop i = .if_ :: .ident x :: .fatarrow :: .ident T.name :: .lbrace :: r₁)
    (hs₁ : StmtSeq ts m (i + 5) es₁ j₁)
    (hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace :: r₂)
    (hs₂ : StmtSeq ts m (j₁ + 3) es₂ j₂) (hr₂ : (KL ts).drop j₂ = .rbrace :: r) :
    ∃ lx l₁ l₂ l, frun (blockInstr ts (m + 3)) i =
      .ok (mkI (.if_ none { params := [], results := [T.full] } (mkI (.get ⟨x, lx⟩) lx)
        ⟨es₁, l₁⟩ (some ⟨es₂, l₂⟩)) l, j₂ + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_if_ident_seq h hs₁ hr₁ hs₂ hr₂

/-- **`loop { body }`**, unlabeled and untyped, from any `stmtList` result for the body. -/
theorem blockInstr_loop {ts : Array LToken} {i j n : Nat} {es : List (Instr Loc)}
    {r₀ r : List Token} (h : (KL ts).drop i = .loop :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 2) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop none { params := [], results := [] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_loop h hs hr

/-- **`loop T { body }`**, unlabeled, with a single value-type block type. -/
theorem blockInstr_loop_typed {ts : Array LToken} {i j n : Nat} {T : SType}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .loop :: .ident T.name :: .lbrace :: r₀)
    (hs : frun (stmtList ts n) (i + 3) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop none { params := [], results := [T.full] } ⟨es, lb⟩) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_loop_typed h hs hr

/-- `exprTail` stops at `{`, at any minimum level. -/
theorem exprTail_lbrace {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc} {k : Kind}
    {r : List Token} (h : (KL ts).drop i = .lbrace :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_exprTail_lbrace h

/-- **`if c { a }` without `else`**, unlabeled and untyped, from any `expr` result for `c`
ending at `{`, any `stmtList` result for the body, and a token after `}` that is not `else`. -/
theorem blockInstr_if_noelse {ts : Array LToken} {i q j n : Nat} {c : Instr Loc} {k : Kind}
    {es : List (Instr Loc)} {u : Token} {r₀ r₁ r : List Token}
    (h : (KL ts).drop i = .if_ :: r₀)
    (hc : frun (expr ts (n + 1) 0 false) (i + 1) = .ok ((c, k), q))
    (hq : (KL ts).drop q = .lbrace :: r₁)
    (hs : frun (stmtList ts n) (q + 1) = .ok (es, j))
    (hr : (KL ts).drop j = .rbrace :: u :: r) (hu : u ≠ .else_) :
    ∃ lb l, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.if_ none { params := [], results := [] } c ⟨es, lb⟩ none) l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_if_noelse h hc hq hs hr hu

/-- **`if x { a }` without `else`**, with an identifier condition and a `StmtSeq` body. -/
theorem blockInstr_if_noelse_ident_seq {ts : Array LToken} {i j m : Nat} {x : String}
    {es : List (Instr Loc)} {u : Token} {r₁ r : List Token}
    (h : (KL ts).drop i = .if_ :: .ident x :: .lbrace :: r₁)
    (hs : StmtSeq ts m (i + 3) es j) (hr : (KL ts).drop j = .rbrace :: u :: r)
    (hu : u ≠ .else_) :
    ∃ lx lb l, frun (blockInstr ts (m + 3)) i =
      .ok (mkI (.if_ none { params := [], results := [] } (mkI (.get ⟨x, lx⟩) lx) ⟨es, lb⟩ none)
        l, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockParse.frun_blockInstr_if_noelse_ident_seq h hs hr hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse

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

Fuel: `blockInstr ts (n + 2)` reads its body with `stmtList ts n`, through `bracedBlock (n + 1)`.
The cursor, token locations and everything after `}` are arbitrary: `blockInstr` does not look
past the closing brace.

Staged separately and not covered here:
* labels `'l: do`, block types (`do (…) -> … {`, `do $t {`);
* `loop`, `while`, `if`/`else`, `try`;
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

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse

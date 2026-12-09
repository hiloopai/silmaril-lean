module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLabelBlockParse

/-! # Labelled production block cursors (token level)

Production `blockInstr` first reads an optional label prefix `'name:`, then dispatches on the next
token. `label` accepts any identifier or keyword spelling as the name (`identOrKeyword?`). The
production renderer prints the prefix `'l: ` before `do`, `loop` and `if`. These lemmas add that
prefix to `BlockParse`'s unlabelled cursors: the result carries `some ⟨l, ll⟩` as its label.

**Token level only.** The premises are about the token-kind window `KL ts`. There is no lexer,
render or text statement.

**Exact premises.** Every lemma below shares the following.
* **Label:** the window starts with `.quote :: u :: .colon`, where `identOrKeyword? u = some l`.
* **Body:** any production `stmtList ts n` result starting just after `{` and ending at a `}`.
  The same `StmtSeq` instances as in `BlockParse` apply (`stmtList_seq`).
* **Condition (`if`):** any production `expr ts (n + 1) 0 false` result from just after `if`,
  stopping at `=>`.
* **Block type:** none, or a single value type `T` (`.ident T.name`), and for `if` exactly
  `=> T`.
* **Suffix:** arbitrary after the closing `}`. `blockInstr` does not look past it.
* **Fuel:** `blockInstr ts (n + 2)`, as for the unlabelled cursors.
* **Locations:** the label, body, branch and whole-instruction locations are existential.

The lemmas:
* `blockInstr_label_do` and `blockInstr_label_do_typed`: `'l: do { … }` and `'l: do T { … }`.
* `blockInstr_label_loop` and `blockInstr_label_loop_typed`: `'l: loop { … }` and
  `'l: loop T { … }`.
* `blockInstr_label_if_typed`: `'l: if c => T { a } else { b }`.

**Reuse.** In production `startsBlockInstr .quote = true`, so each result feeds
`BlockOperandParse.operand_block` (operand position) and `StmtBlockParse.stmtList_blk`
(statement position) unchanged. The proofs reuse `BlockParse`'s `frun_bracedBlock` and
`frun_blockType_val` read-only.

**Not covered:** `br 'l` and other label uses, label resolution and scoping, `while`, `try`,
labelled untyped `if`, other block types, the text level, lowering, typing and any round trip.
No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- Production `label` reads `'u` when `u` is an identifier or keyword spelling `l`. -/
theorem label_of {ts : Array LToken} {i : Nat} {u : Token} {l : String} {r : List Token}
    (h : (KL ts).drop i = .quote :: u :: r) (hu : identOrKeyword? u = some l) :
    ∃ ll, frun (label ts) i = .ok (⟨l, ll⟩, i + 2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_label h hu

/-- **`'l: do { body }`**. -/
theorem blockInstr_label_do {ts : Array LToken} {i j n : Nat} {u : Token} {l : String}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .do_ :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 5) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block (some ⟨l, ll⟩) { params := [], results := [] } ⟨es, lb⟩) lo, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_blockInstr_label_do h hu hs hr

/-- **`'l: do T { body }`**, with a single value-type block type. -/
theorem blockInstr_label_do_typed {ts : Array LToken} {i j n : Nat} {u : Token}
    {l : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .do_ :: .ident T.name :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 6) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.block (some ⟨l, ll⟩) { params := [], results := [T.full] } ⟨es, lb⟩) lo,
        j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_blockInstr_label_do_typed h hu hs hr

/-- **`'l: loop { body }`**. -/
theorem blockInstr_label_loop {ts : Array LToken} {i j n : Nat} {u : Token} {l : String}
    {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .loop :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 5) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop (some ⟨l, ll⟩) { params := [], results := [] } ⟨es, lb⟩) lo, j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_blockInstr_label_loop h hu hs hr

/-- **`'l: loop T { body }`**, with a single value-type block type. -/
theorem blockInstr_label_loop_typed {ts : Array LToken} {i j n : Nat} {u : Token}
    {l : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .loop :: .ident T.name :: .lbrace :: r₀)
    (hu : identOrKeyword? u = some l)
    (hs : frun (stmtList ts n) (i + 6) = .ok (es, j)) (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ ll lb lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.loop (some ⟨l, ll⟩) { params := [], results := [T.full] } ⟨es, lb⟩) lo,
        j + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_blockInstr_label_loop_typed
    h hu hs hr

/-- **`'l: if c => T { a } else { b }`**, from any `expr` result for the condition ending at
`=>`. -/
theorem blockInstr_label_if_typed {ts : Array LToken} {i q j₁ j₂ n : Nat} {u : Token}
    {l : String} {T : SType} {c : Instr Loc} {k : Kind} {es₁ es₂ : List (Instr Loc)}
    {r₀ r₁ r₂ r : List Token}
    (h : (KL ts).drop i = .quote :: u :: .colon :: .if_ :: r₀)
    (hu : identOrKeyword? u = some l)
    (hc : frun (expr ts (n + 1) 0 false) (i + 4) = .ok ((c, k), q))
    (hq : (KL ts).drop q = .fatarrow :: .ident T.name :: .lbrace :: r₁)
    (hs₁ : frun (stmtList ts n) (q + 3) = .ok (es₁, j₁))
    (hr₁ : (KL ts).drop j₁ = .rbrace :: .else_ :: .lbrace :: r₂)
    (hs₂ : frun (stmtList ts n) (j₁ + 3) = .ok (es₂, j₂))
    (hr₂ : (KL ts).drop j₂ = .rbrace :: r) :
    ∃ ll l₁ l₂ lo, frun (blockInstr ts (n + 2)) i =
      .ok (mkI (.if_ (some ⟨l, ll⟩) { params := [], results := [T.full] } c ⟨es₁, l₁⟩
        (some ⟨es₂, l₂⟩)) lo, j₂ + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.frun_blockInstr_label_if_typed
    h hu hc hq hs₁ hr₁ hs₂ hr₂

end Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse

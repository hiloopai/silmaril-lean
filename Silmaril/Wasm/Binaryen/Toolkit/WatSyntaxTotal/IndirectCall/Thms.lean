module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.IndirectCall.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.IndirectCall.Readback

/-! # Explicit-index indirect and tail calls: read-back and index scope

* **Parametric instruction inverse:** under `CanonicalPolicy.extended`,
  `call_indirect t (type y)` and `return_call_indirect t (type y)` read back for every `t`, `y`
  and tail (`callIndirect_step`, `returnCallIndirect_step`). The context-dependent builder side
  takes `functionType? J y = some ft` explicitly (`callIndirect_tree`,
  `returnCallIndirect_tree`).
* **Syntax-only case** (`indirectModule`, table-free): the canonical tree (`syntax_ind`) is read
  back exactly by the extended canonical parser (`parseCanonical_ind_extended`) and rejected by the
  disabled one (`parseCanonical_ind_legacy`). So `parseSupported?` reads it on the canonical path
  (`parseSupported_ind`), and `canonicalReadback_ind` is exact. It is **not** a valid Wasm module:
  table index 0 names no table (`indirectModule_not_inScope`).
* **In-scope case** (`tableModule`, one `funcref` table): both indices are in scope
  (`tableModule_inScope`), and its read-back is exact (`canonicalReadback_table`). The canonical
  parser has no `table` field case under any policy (`parseCanonical_table_policy`), so this
  read-back goes through the `Source.module?` fallback (`parseSupported_table`), not the new arms.

`IndirectIndicesInScope` is index scope only (tables and declared function types), not
validation, and no read-back theorem assumes it.

**What is read back.**
* The step, tree, `parseCanonical_*` and `parseSupported_*` theorems are **S-expression**
  read-back: from a `Text.SExp` tree to a module. They say nothing about strings.
* `canonicalReadback_ind` and `canonicalReadback_table` go module, tree, text, tree, module. The
  text step is the general `renderModule_exec_total`: *some* rendered text lexes back to the same
  tree. No theorem names that text.
* The concrete strings in `IndirectCall/Example` are executable `#guard`s on the renderer's output
  only: they are not kernel-checked, and they do not parse or lex the string.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem callIndirect_step (t : TableIdx) (y : TypeIdx) (fuel : Nat) (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1)
        (K "call_indirect" :: K (toString t.toNat) :: L [K "type", K (toString y.toNat)] :: rest)
        .extended =
      (parseInstructionsFuel? fuel rest .extended).map (.callIndirect t y :: ·) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callIndirect_step t y fuel rest

theorem returnCallIndirect_step (t : TableIdx) (y : TypeIdx) (fuel : Nat)
    (rest : List Text.SExp) :
    parseInstructionsFuel? (fuel + 1)
        (K "return_call_indirect" :: K (toString t.toNat) ::
          L [K "type", K (toString y.toNat)] :: rest) .extended =
      (parseInstructionsFuel? fuel rest .extended).map (.returnCallIndirect t y :: ·) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.returnCallIndirect_step t y fuel rest

theorem callIndirect_tree {J : Text.Core.IdCtx} {t : TableIdx} {y : TypeIdx} {ft : FuncType}
    (hy : functionType? J y = some ft) (f : Nat) :
    instructionTreeAtFuel? (f + 1) J (.callIndirect t y) =
      some [K "call_indirect", K (toString t.toNat), L [K "type", K (toString y.toNat)]] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callIndirect_tree hy f

theorem returnCallIndirect_tree {J : Text.Core.IdCtx} {t : TableIdx} {y : TypeIdx}
    {ft : FuncType} (hy : functionType? J y = some ft) (f : Nat) :
    instructionTreeAtFuel? (f + 1) J (.returnCallIndirect t y) =
      some [K "return_call_indirect", K (toString t.toNat),
        L [K "type", K (toString y.toNat)]] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.returnCallIndirect_tree hy f

theorem syntax_ind : moduleSyntax? indirectModule = some indirectTree :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.syntax_ind

/-- The extended canonical parser reads the witness back exactly. -/
theorem parseCanonical_ind_extended :
    parseCanonicalWith? .extended indirectTree = some indirectModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseCanonical_ind_extended

/-- The disabled policy rejects the witness. -/
theorem parseCanonical_ind_legacy : parseCanonical? indirectTree = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseCanonical_ind_legacy

/-- **`parseSupported?` reads the witness on the canonical path.** -/
theorem parseSupported_ind : parseSupported? indirectTree = some indirectModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported_ind

/-- Type index 0 names the function type `(i32) → i32` of the witness. -/
theorem type0_funcTypeAt : FuncTypeAt indirectModule ty0 :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.type0_funcTypeAt

theorem profile_ind : WatProfile indirectModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.profile_ind

/-- **Exact round trip** through canonical Core WAT: module, tree, text, tree, module.
The text is the existential one from `renderModule_exec_total`; no theorem fixes the string. -/
theorem canonicalReadback_ind : canonicalReadback? indirectModule = some indirectModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalReadback_ind

/-- The syntax-only case is not in scope: table index 0 names no table. -/
theorem indirectModule_not_inScope : ¬ IndirectIndicesInScope indirectModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.indirectModule_not_inScope

/-- The in-scope case: both indices name an existing table and a declared function type. -/
theorem tableModule_inScope : IndirectIndicesInScope tableModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.tableModule_inScope

theorem syntax_table : moduleSyntax? tableModule = some tableTree :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.syntax_table

/-- The canonical parser rejects the in-scope tree under every policy (no `table` field case). -/
theorem parseCanonical_table_policy (p : CanonicalPolicy) :
    parseCanonicalWith? p tableTree = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseCanonical_table_policy p

/-- `parseSupported?` reads the in-scope tree back exactly, through the fallback. -/
theorem parseSupported_table : parseSupported? tableTree = some tableModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported_table

theorem profile_table : WatProfile tableModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.profile_table

/-- **Exact read-back of the in-scope case** through canonical Core WAT (fallback path).
The text is the existential one from `renderModule_exec_total`; no theorem fixes the string. -/
theorem canonicalReadback_table : canonicalReadback? tableModule = some tableModule :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalReadback_table

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.IndirectCall

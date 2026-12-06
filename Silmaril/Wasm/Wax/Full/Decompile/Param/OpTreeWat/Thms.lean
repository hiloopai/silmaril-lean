module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipelineOfLower.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWat

/-! # Operator-tree modules through canonical Core WAT

Two statements, kept separate.

* **Unconditional WAT half** (`treeMod_canonicalReadback`): for every integer type `t` and every
  operator tree `e`, the module `treeMod t (e.code t)` round-trips exactly through canonical Core
  WAT. The chain is `moduleSyntax?`, the production renderer, the production lexer, then
  `parseSupported?`. It holds because the module is in `LocalBody`'s `LocalFunctionsExports`
  (`treeMod_localFunctionsExports`): one numeric declaration `([t, t], [t])`, one function whose
  body is `local.get` leaves and integer binary operators, and the export `"run"`. It assumes
  nothing about Wax.
* **Composed Wax-output corollary** (`pipeline_treeMod_canonicalReadback_of_lowerTree`): under
  **exactly** the existing open lowering premise `Task.lowerTree t e`, the production Wax pipeline
  returns `treeMod t (e.code t)` (`pipeline_treeMod_of_lowerTree`), and that module round-trips
  through canonical Core WAT. The pipeline half is only as strong as that premise. Wax pipeline
  success is not asserted independently, and the lowering lane's obligation is untouched.

Text read-back, not Wasm validation: local indices are below 2 by construction of `OpTree`, but
the WAT profile does not check them.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Every operator-tree module is in `LocalBody`'s profile. -/
theorem treeMod_localFunctionsExports (t : IntType) (e : OpTree) :
    LocalFunctionsExports (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.treeMod_member t e

/-- **Unconditional WAT half**: every operator-tree module round-trips through canonical Core
WAT. -/
theorem treeMod_canonicalReadback (t : IntType) (e : OpTree) :
    canonicalReadback? (treeMod t (e.code t)) = some (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.treeMod_canonicalReadback t e

/-- **Composed Wax-output corollary**, under exactly the existing `Task.lowerTree t e` premise:
the production pipeline returns the module, and the module round-trips through canonical Core
WAT. -/
theorem pipeline_treeMod_canonicalReadback_of_lowerTree (t : IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    RoundTrip.pipeline (treeMod t (e.code t)) = .ok (treeMod t (e.code t)) ∧
      canonicalReadback? (treeMod t (e.code t)) = some (treeMod t (e.code t)) :=
  ⟨pipeline_treeMod_of_lowerTree t e hL, treeMod_canonicalReadback t e⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param

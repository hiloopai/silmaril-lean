module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBodyGrammar

/-! # A `KTree`'s resolved body meets the writer's per-body premises

`KTree.bcode` (`KTreesBody`) is the explicit resolved body of a `KTree`, and `KTree.code` is its
Core code. The per-body premises of `multiOutput_decode` (`MultiFnWriter`) that are about the
body's shape, and not its resolution, hold for every tree:
* **Grammar:** `KTree.frag_bcode`. The body is in `CoreGrammar`'s fragment `Frag.list`: it is
  made of `local.get`, integer constants, integer binary operators and `call`.
* **No hints:** `KTree.hasHints_bcode` and `KTree.attachHints_bcode`. The body carries no
  `hinted` node, and attaching the empty hint list leaves it unchanged.
* **No data indices:** `KTree.dataIdxs_code`. The Core code mentions no data segment.

**Scope.**
* These are structural facts about one body. There are no premises: not on calls, sizes or
  locals.
* Resolution (`resolvesBodyC_bcode`, `resolve_ktreesLowered_bcode`) and the Core image
  (`toCore_bcode`) are `KTreesBody`'s.
* The writer's format-size premises and the decoder's `maxLocals` limit are not discharged here.
  They stay explicit in any composition with `multiOutput_decode`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **A tree's resolved body is in the Core grammar fragment.** -/
theorem KTree.frag_bcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Binary.CoreGrammar.Frag.list c.bcode = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP.frag_bcode c

/-- **A tree's resolved body carries no hints.** -/
theorem KTree.hasHints_bcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Binary.hasHints c.bcode = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP.hasHints_bcode c

/-- **Attaching no hints leaves a tree's resolved body unchanged.** -/
theorem KTree.attachHints_bcode {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Target.attachHints [] c.bcode = .ok c.bcode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP.attachHints_bcode c

/-- **A tree's Core code mentions no data index.** -/
theorem KTree.dataIdxs_code {t : Silmaril.Wasm.IntType} (c : KTree t) :
    Silmaril.Wasm.Binary.Core.Expr.dataIdxs c.code = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyGrammarP.dataIdxs_code c

end Silmaril.Wasm.Wax.Full.Decompile.Param

module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallFrag

/-! # An `LCall` function's resolved body is in the Core grammar fragment

`lcBcode f` (`LCallResolve`, #9962) is the explicit resolved body of an `LCFn`. It is made of each
write's code and `local.set`, then the value's code. A tree's code `LCTree.bcode` is made of
`local.get`, integer constants, integer binary operators and `call`.
* **`LCTree.frag_bcode`**: every tree's resolved code is in `CoreGrammar`'s fragment `Frag.list`.
* **`frag_lcBcode`**: so is every function's resolved body.

This is the family-specific piece of the per-body premises of `multiOutput_decode`
(`MultiFnWriter`), the analogue of `KTree.frag_bcode`. The rest follow from `Frag` membership
through `CoreGrammar`'s shared obligations, applied as given:
* hint-freeness and empty hint attachment, by `Frag.hintFree`;
* no data index in the Core image, by `Frag.dataIdxs` with `toCore_lcBcode`;
* the frame's emitted body bytes and their Core grammar, by `frame_bodies`.

**Scope.**
* Both theorems have no premises: not on calls, widths, sizes or locals.
* Resolution (`resolvesBodyC_lcBcode`) and the Core image (`toCore_lcBcode`) are
  `LCallResolve`'s.
* The writer's format-size premises and the decoder's `maxLocals` limit are not discharged here.
  They stay explicit in any composition with `multiOutput_decode`.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **A tree's resolved code is in the Core grammar fragment.** -/
theorem LCTree.frag_bcode {t : Silmaril.Wasm.IntType} {n : Nat} (c : LCTree t n) :
    Binary.CoreGrammar.Frag.list c.bcode = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallFragP.frag_bcode c

/-- **A function's resolved body is in the Core grammar fragment.** -/
theorem frag_lcBcode (f : LCFn) : Binary.CoreGrammar.Frag.list (lcBcode f) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallFragP.frag_lcBcode f

end Silmaril.Wasm.Wax.Full.Decompile.Param

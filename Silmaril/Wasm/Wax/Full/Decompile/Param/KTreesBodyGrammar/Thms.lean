module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBodyGrammar

/-! # A `KTree`'s resolved body is in the Core grammar fragment

`KTree.bcode` (`KTreesBody`) is the explicit resolved body of a `KTree`. **`KTree.frag_bcode`**:
for every tree, it is in `CoreGrammar`'s fragment `Frag.list`. It is made of `local.get`,
integer constants, integer binary operators and `call`.

This is the family-specific piece of the per-body premises of `multiOutput_decode`
(`MultiFnWriter`). The rest follow from `Frag` membership through `CoreGrammar`'s shared
obligations, applied as given:
* hint-freeness and empty hint attachment, by `Frag.hintFree`;
* no data index in the Core image, by `Frag.dataIdxs` with `KTree.toCore_bcode`;
* the frame's emitted body bytes and their Core grammar, by `frame_bodies`.

**Scope.**
* `frag_bcode` has no premises: not on calls, sizes or locals.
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

end Silmaril.Wasm.Wax.Full.Decompile.Param

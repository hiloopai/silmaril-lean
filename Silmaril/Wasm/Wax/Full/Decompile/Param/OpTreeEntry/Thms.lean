module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The production function-entry lowering state for `treeSign t` binds both parameters to
themselves, innermost (`x_1`) first. -/
theorem lowerEntry_treeSign_locals (t : Silmaril.Wasm.IntType) :
    (Fragment.lowerEntry none (treeSign t).params).locals =
      [(Convert.localName 1, Convert.localName 1), (Convert.localName 0, Convert.localName 0)] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry.lowerEntry_treeSign_locals t

/-- Entry-local lookup for either parameter of `treeSign t`: the lookup premise of
`lowerWith_get_local_ann` at the driver's initial lowering state, with `w = x_k`. -/
theorem lowerEntry_treeSign_lookup (t : Silmaril.Wasm.IntType) (k : Fin 2) :
    (Fragment.lowerEntry none (treeSign t).params).locals.lookup (Convert.localName k.val) =
      some (Convert.localName k.val) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry.lowerEntry_treeSign_lookup t k

end Silmaril.Wasm.Wax.Full.Decompile.Param

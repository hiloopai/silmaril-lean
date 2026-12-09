module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open Preexec (Edges)
open Preexec.ActionMap

/-- The parameter-free reader case of `do_file`: concatenate the global and
function inventories; prepend global-to-function candidate edges before the
internal orders. The function's taint candidates are supplied separately.
Dropping guards here forgets their values, not their action positions. -/
@[expose] def readerInput (globals : List Row) (globalProd : Edges) (reader : Output)
    (readerTid : Int) (deps : Deps) : Input :=
  ⟨globals ++ reader.ids.map (⟨·,readerTid⟩),
    cartesian (globals.map Row.id) reader.ids ++ globalProd ++ reader.po, deps⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

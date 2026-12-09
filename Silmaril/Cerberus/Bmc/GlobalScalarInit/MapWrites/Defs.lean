module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites

open CoreAdapter (Path)
open Preexec.ActionMap.Writes (Entry install stepIds)

/-- The map stages of `Syntax.body` for the selected single writable global.
The emission callback is scoped to that initializer, not to the reader.
`do_create` contributes the allocation store at the initial thread, whereas
the explicit `IStore` uses the current thread. Both source leaves are
positive. The three `Esseq` steps are factored after UID resolution. -/
@[expose] def initializer (emit : Path → Option Nat) (initialTid tid : Int) :
    Option Preexec.ActionMap.Writes.Map := do
  let alloc ← emit (Stage.path .create)
  let store ← emit (Stage.path .store)
  if alloc = store then none else
    let seed := install (fun _ => none) [⟨⟨alloc,initialTid⟩,true⟩,⟨⟨store,tid⟩,true⟩]
    let m ← stepIds seed true [store] []
    let m ← stepIds m true [] [store]
    stepIds m true [alloc] [store]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.MapWrites

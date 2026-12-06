module

public import Silmaril.Cerberus.Bmc.Preexec.Defs

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap

/-- The fields read by pinned `mk_preexec` before memory installation. The
map key is external to the row and must not be used as its action ID. -/
structure Row where
  id : ActionId
  tid : Int
  deriving DecidableEq, Repr

structure Deps where
  addr : Edges
  data : Edges
  ctrl : Edges
  deriving DecidableEq, Repr

structure Projected where
  ordinary : List Row
  initial : List Row
  po : Edges
  asw : Edges
  deps : Deps
  deriving DecidableEq, Repr

abbrev Table := ActionId → Option Row
abbrev Parents := Int → Option Int

/-- Inputs at the boundary between `do_file` and `mk_preexec`. -/
structure Input where
  actions : List Row
  prod : Edges
  deps : Deps

/-- Resolve eagerly, preserving duplicates, order, and endpoint direction.
A missing entry is an explicit rejection (the pin uses `Pmap.find`). -/
@[expose] def resolve (m : Table) (xs : Edges) : Option (List (Row × Row)) :=
  xs.mapM fun (a,b) => do return (← m a, ← m b)

@[expose] def related (parents : Parents) (a b : Int) : Bool :=
  parents a == some b || parents b == some a

@[expose] def ids (r : Row × Row) : Edge := (r.1.id,r.2.id)

/-- ID/thread projection of pinned `mk_preexec`. Partition the *supplied
list*, not the final action map. Look up all relation endpoints in the
final map, then filter dependencies on resolved `po` IDs. No guard is
consulted here. -/
@[expose] def project (m : Table) (parents : Parents) (initialTid : Int) (actions : List Row)
    (rawPo : Edges) (deps : Deps) : Option Projected := do
  let candidates ← resolve m rawPo
  let addr ← resolve m deps.addr
  let data ← resolve m deps.data
  let ctrl ← resolve m deps.ctrl
  let po := (candidates.filter fun (a,b) => a.tid == b.tid).map ids
  let asw := (candidates.filter fun (a,b) => related parents a.tid b.tid).map ids
  let inPo := fun es => (es.map ids).filter po.contains
  return ⟨actions.filter (·.tid != initialTid),actions.filter (·.tid == initialTid),
    po,asw,⟨inPo addr,inPo data,inPo ctrl⟩⟩

end Silmaril.Cerberus.Bmc.Preexec.ActionMap

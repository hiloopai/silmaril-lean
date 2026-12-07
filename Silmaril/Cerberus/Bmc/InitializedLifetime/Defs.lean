module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs

/-! One evaluated `memop_vcs` pair: an admitted global load and an observed Kill. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime

open Core Core.Dynamics Preexec GlobalScalarInit InitializedPointers

/-- For two allocated PNVI operands `compare_provs` compares the singleton
provenance lists, not the addresses or the complete pointer values. -/
def singletonIntersects (head kill : ObjectFields) : Bool :=
  head.provenance == kill.provenance

/-- Observations from the same evaluated source instance. `beforeKill` is
`hb(load, kill)` (not its converse); `id` names the supplied Kill event. -/
structure PairFacts where
  id : ActionId
  loadGuard : Bool
  killGuard : Bool
  beforeKill : Bool

def pair (loadId : ActionId) (obs : PairFacts) (head kill : ObjectFields) : Bool :=
  !(obs.loadGuard && obs.killGuard && (loadId != obs.id) && !obs.beforeKill &&
    singletonIntersects head kill)

/-- A checked symbol-operand snapshot for the supplied Kill. `none` is outside
the allocated-object fragment, not a claim of disjointness or valid lifetime. -/
def killFields (env : Env) (ptr : Sym) : Option ObjectFields :=
  match InitializedPointerEnv.snapshot env ptr.key with
  | some (.objectPointer f) => some f
  | _ => none

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

def checkPair (p : BodyRead.Prepared file conversion fn o ambient) (obs : PairFacts)
    (killEnv : Env) (killOperand : Sym) : Option Bool :=
  (killFields killEnv killOperand).map (pair p.id obs (BodyRead.fields p.global))

end Silmaril.Cerberus.Bmc.InitializedLifetime

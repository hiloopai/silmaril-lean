module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs

/-! The source inventory for `memop_vcs`, before guard and HB evaluation. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier

open Core Core.Dynamics Preexec PreexecCat GlobalScalarInit

/-- `ConcreteRC11.Form.memop` does not distinguish these upstream subtypes. -/
inductive MemopRole where
  | ptrValidForDeref | ptrDiff | ptrArrayShift
  deriving DecidableEq

variable {σ : Type} {pre : Preexecution σ}

/-- Roles of the source actions in the `initialActions ++ actions` carrier.
IDs must be unique; form and Memop subtype are exact source observations, not
inferred from the display label. The subtype of a non-Memop is unused. -/
structure Source (pre : Preexecution σ) where
  unique : idsUnique pre
  event : Vertex pre → ConcreteRC11.Event
  memop : Vertex pre → MemopRole

def isHead (src : Source pre) (a : Vertex pre) : Bool :=
  decide (pre.initialActions.length ≤ a.val) &&
  match (src.event a).form with
  | .load _ | .store _ | .rmw _ | .kill => true
  | .fence _ => false
  | .memop => decide (src.memop a ≠ .ptrValidForDeref)

def isKill (src : Source pre) (a : Vertex pre) : Bool :=
  decide ((src.event a).form = .kill)

/-- The head filter only scans ordinary actions; the Kill filter scans both
partitions. Reverse the forward product to match the source's cons-fold order. -/
def candidates (src : Source pre) : List (Vertex pre × Vertex pre) :=
  let vs := Cat.vertices (ids pre).length
  let heads := vs.filter (isHead src)
  let kills := vs.filter (isKill src)
  (heads.flatMap fun a => kills.map fun k => (a, k)).reverse

/-- Guard values and the directed `hb` cell before any result/visibility filter. -/
def facts (pre : Preexecution σ) (v : σ) (hb : Cat.Matrix (ids pre).length)
    (a k : Vertex pre) : PairFacts :=
  ⟨actionId pre k, activeB pre v (actionId pre a), activeB pre v (actionId pre k), hb a k⟩

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

/-- Attach the checked lifetime predicate to a candidate pair for the admitted
load. The caller still supplies source identity for that load ID and the Kill's
symbol and environment. No arbitrary candidate head is treated as this load. -/
def checkLoadPair (src : Source pre) (v : σ) (hb : Cat.Matrix (ids pre).length)
    (p : BodyRead.Prepared file conversion fn o ambient) (a k : Vertex pre)
    (killEnv : Env) (killOperand : Sym) : Option Bool :=
  if isHead src a && isKill src k && (actionId pre a == p.id) &&
      decide ((src.event a).form = .load .na) then
    checkPair p (facts pre v hb a k) killEnv killOperand
  else none

end Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier

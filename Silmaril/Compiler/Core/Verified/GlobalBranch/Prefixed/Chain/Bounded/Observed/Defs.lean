module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed

open CoreAdapter Continuation ActionCache Producer Generic.GuardJoin.Occurrence Preexec

/-- The reader partition only. Native UIDs and action IDs have independent supplies. -/
structure WriteRow where
  path : Path
  uid : Nat
  aids : List Nat
  deriving DecidableEq

structure ReaderLog where
  writes : List WriteRow
  emissions : List (Path × Nat)
  supplied : List Nat
  po : Edges

def ReaderLog.links (r : ReaderLog) := r.emissions.map fun (p,i) => (i,Replay.leaf p)

def ReaderLog.localCache (r : ReaderLog) : Option Table :=
  r.writes.mapM fun w => do return (pathCode w.path, ← w.aids.mapM (fun i => r.links.lookup i))

def ReaderLog.localPo (r : ReaderLog) : Option Edges :=
  r.po.mapM fun (i,j) => do return (← r.links.lookup i, ← r.links.lookup j)

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)
  (a : EndOf q n) (b : Bool) (r : ReaderLog)

/-- Match each observed column to a separate traversal. The checks do not
specify a mask, expected edges, or concrete native IDs. -/
structure Match : Prop where
  structural : Replay.Checks q a b
  sites : r.emissions.map Prod.fst = q.body.rows.map Prod.fst
  rows : r.emissions.map Prod.snd = r.supplied
  unique : r.supplied.Nodup
  fresh : (r.writes.map WriteRow.uid).Nodup
  paths : ∃ vs, visits (Replay.scope q a b) (walkFuel q n) [] q.source = some vs ∧
    vs.map Visit.path = r.writes.map WriteRow.path
  cache : ∃ log, derive (Replay.scope q a b) (walkFuel q n) [] q.source = some log ∧
    r.localCache = some log
  order : ∃ out, Replay.produce q a b = some out ∧ r.localPo = some out.po

def check : Option (PLift (Match q a b r)) := do
  let ⟨h⟩ ← Replay.check q a b
  let s := Replay.scope q a b
  let ⟨vs,hv⟩ ← (visits s (walkFuel q n) [] q.source).attach
  let ⟨log,hl⟩ ← (derive s (walkFuel q n) [] q.source).attach
  let ⟨out,ho⟩ ← (Replay.produce q a b).attach
  if ok : r.emissions.map Prod.fst = q.body.rows.map Prod.fst ∧
      r.emissions.map Prod.snd = r.supplied ∧ r.supplied.Nodup ∧
      (r.writes.map WriteRow.uid).Nodup ∧ vs.map Visit.path = r.writes.map WriteRow.path ∧
      r.localCache = some log ∧ r.localPo = some out.po then
    return ⟨⟨h,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,⟨vs,hv,ok.2.2.2.2.1⟩,
      ⟨log,hl,ok.2.2.2.2.2.1⟩,⟨out,ho,ok.2.2.2.2.2.2⟩⟩⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed

module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Generated.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.GeneratedRegistration

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

open Core Core.Dynamics CoreAdapter Preexec PreexecCat WitnessSmt RankedReplay Producer GuardJoin
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {z : Choices (ids (preexec a l tid)).length} {n : Nat}
  {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source}
  {u : Upstream} {es : List Emission} {e : Emission}

/-- The local UID and leaf come from the actual successful scoped producer;
the static reader inventory includes the inactive arm. -/
theorem readerWitness (h : Occurrence.Origin g z n o) (r : Rank a.rows.length)
    (path : Path) (hp : a.path r = (.reader,path)) :
    o.scope.uid path = some (Occurrence.pathCode path) ∧
      o.scope.leaf path = some (rankId r) ∧ o.reader.actions = GuardJoin.inventory a tid :=
  readerWitnessProof h r path hp

/-- A successful normalized scoped producer and typed leaf resolution supply
all local inventory, key and action witnesses. Supplying just the per-leaf
pin premises constructs the pointwise relation, without checking any final
receipt lists. -/
def generatedReader (h : Occurrence.Origin g z n o) (r : Rank a.rows.length)
    (path : Path) (hp : a.path r = (.reader,path))
    (t : {t : Skeleton.TypedSite // (t.identity.root,t.identity.path) = g.inventory.path (g.rankVertex r) ∧
      t.aid = actionId (preexec a l tid) (g.rankVertex r)})
    (resolved : rootedSiteAt g (g.rankVertex r) = some t) (pin : PinLeaf p u es t.val e) :
    GeneratedReader g u es n o r path e := generatedReaderProof h r path hp t resolved pin

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

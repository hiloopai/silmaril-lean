module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Registration.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

open Core Core.Dynamics CoreAdapter Preexec PreexecCat WitnessSmt RankedReplay Producer GuardJoin
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission TypedSite rowMatches)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- What pin-side generation still has to provide at the selected typed
site. No graph, memory allocation, or solver conclusion is assumed. -/
structure PinLeaf (p : TypedProfile.FileProjection) (u : Upstream) (es : List Emission)
    (t : TypedSite) (e : Emission) : Prop where
  observed : e ∈ es
  identity : e.identity = t.identity
  reader : u.functionKey = p.reader.number
  actionRow : rowMatches u (e,t) = true
  rowUnique : u.rows.countP (fun row => row.id == e.aid) = 1
  unique : ∀ other ∈ es, Aliases e other → other = e

/-- The reader half of the join. Initializer Create and explicit Store are
outside this reader namespace and are not inferred from a reader rank. -/
structure GeneratedReader (g : Checked a l tid) (u : Upstream) (es : List Emission)
    (n : Nat) (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (r : Rank a.rows.length) (path : Path) (e : Emission) where
  registered : Leaf g u es (g.rankVertex r)
  emission : registered.binding.1 = e
  norm : registered.normalizedKey = (.reader, Occurrence.pathCode path)
  localAction : registered.binding.2.aid = rankId r
  uid : o.scope.uid path = some (Occurrence.pathCode path)
  leaf : o.scope.leaf path = some (rankId r)
  inventory : o.reader.actions = GuardJoin.inventory a tid

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

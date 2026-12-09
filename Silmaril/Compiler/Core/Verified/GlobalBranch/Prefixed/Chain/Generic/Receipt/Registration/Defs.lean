module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

open Core Core.Dynamics Preexec PreexecCat WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader
open Skeleton (Upstream Emission Binding rowMatches)

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- Collisions in any one of the three registration indices matter, even
if the other fields of the colliding observation have been changed. -/
abbrev Aliases (e other : Emission) : Prop :=
  e.uid = other.uid ∨ e.aid = other.aid ∨
    (e.identity.root, e.identity.path) = (other.identity.root, other.identity.path)

/-- One typed leaf registered at one pinned emission UID and action ID.
No raw/projected relation or model readout is a premise. -/
structure Leaf (g : Checked a l tid) (u : Upstream) (es : List Emission)
    (v : Vertex (preexec a l tid)) where
  binding : Binding
  resolved : siteAt g v = some binding.2
  emitted : binding.1 ∈ es
  identity : binding.1.identity = binding.2.identity
  reader : u.functionKey = p.reader.number
  actionRow : rowMatches u binding = true
  rowUnique : u.rows.countP (fun row => row.id == binding.1.aid) = 1
  unique : ∀ e ∈ es, Aliases binding.1 e → e = binding.1

/-- Keep the initializer and reader in separate path namespaces. The
normalized key is not a claim about the pin's numeric UID allocator. -/
def Leaf.normalizedKey {g : Checked a l tid} {u : Upstream} {es : List Emission}
    {v : Vertex (preexec a l tid)} (r : Leaf g u es v) : Branch.PathRoot × Nat :=
  (r.binding.2.identity.root, GuardJoin.Occurrence.pathCode r.binding.2.identity.path)

/-- Resolve a single ranked site on the typed syntax and join its full
identity to leaf provenance, then check only the addressed action row.
This intentionally does not invoke the whole-skeleton receipt checker. -/
def check (g : Checked a l tid) (u : Upstream) (es : List Emission)
    (v : Vertex (preexec a l tid)) : Option (Leaf g u es v) := do
  let ⟨t,ht⟩ ← (siteAt g v).attach
  let ⟨e,he⟩ ← (es.find? fun e => decide (e.identity = t.identity)).attach
  if h : e.identity = t.identity ∧ u.functionKey = p.reader.number ∧ rowMatches u (e,t) = true ∧
      u.rows.countP (fun row => row.id == e.aid) = 1 ∧ (∀ other ∈ es, Aliases e other → other = e) then
    some ⟨(e,t),ht,List.mem_of_find?_eq_some he,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt.Registration

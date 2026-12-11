module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Scope
public import Silmaril.Logic.Lem.Datatype.Indexed.Operators

/-! # Allocations and exports with a separate profile per member -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

structure IndexedAllocation (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) where
  family : Indexed.Family
  allocated : family ∈ P.indexed
  batch : Indexed.Batch s.path (environment family.before s.visible ds) ds
  same : batch.schema = family.schema
  bindings : BindingsMatch P.ledger batch.scope s.path ds

variable {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}

theorem IndexedAllocation.realizes (a : IndexedAllocation P s ds) : a.batch.labels.Realizes P.types := by
  change a.batch.schema.labels.Realizes P.types
  rw [a.same]; exact P.realizesIndexed _ a.allocated

namespace Mixed
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} (L : Indexed.Labels G heads)

def ctor (i : H.Index) (c : G.Tag i) : Entry L.fragment :=
  ⟨_, .ctor i c anchor⟩

variable {L}

/-- Lookup in the correct channel, through a hom preserving the meanings
of the *whole* family. The constructor equation therefore holds at every size. -/

def Exports (v : Frame) (h : L.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  letI := v.types
  let k := H.modulePath ++ [x]
  ∃ f : Pattern.Includes v.runtime h.model,
    if (heads i).numArity = 0 then v.lookup k = some ((ctor L i c).map f.hom)
    else v.familyAt k = some ((L.ctorFamily i c).map f.hom)

end Mixed
end Silmaril.Logic.Lem.Datatype.Adapter

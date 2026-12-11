module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Thms

/-! # Scoped rechecking of one preallocated iterated unary family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

structure NestedAllocation (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) where
  family : Iterated
  allocated : family ∈ P.nested
  decl : Surface.TypeDef
  one : ds = [decl]
  formed : Nested.Link.Formed family.family family.before s decl
  names : (Nested.Link.publication formed.val.val).values = List.ofFn family.names
  bindings : BindingsMatch P.ledger formed.val.val.scope s.path ds

variable {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}

abbrev NestedAllocation.original (a : NestedAllocation P s ds) := a.formed.val.val

theorem NestedAllocation.realizes (a : NestedAllocation P s ds) : a.original.family.Realizes P.types := by
  rw [a.formed.property.1]; exact P.realizesNested _ a.allocated

theorem NestedAllocation.path (a : NestedAllocation P s ds) : a.family.family.path = s.path :=
  congrArg Nested.Family.path a.formed.property.1.symm

theorem NestedAllocation.members (a : NestedAllocation P s ds) :
    [a.family.family.name] = (Source.inductives ds).map (·.name.val) := by
  have h : a.family.family.name = a.decl.name.val := congrArg Nested.Family.name a.formed.property.1.symm
  simp [h, a.one, Source.inductives, a.original.variant]

def Prepared.iteration (P : Prepared) (s : Scope) (d : Surface.TypeDef) (g : Iterated)
    (mem : g ∈ P.nested) : Check (NestedAllocation P s [d]) := do
  let b ← Nested.Link.form g.family g.before s d
  if ok : (Nested.Link.publication b.val.val).values = List.ofFn g.names ∧
      BindingsMatch P.ledger b.val.val.scope s.path [d] then
    return ⟨g, mem, d, rfl, b, ok.1, ok.2⟩
  else reject d.name.span "different nested datatype bindings"

abbrev NoNestedAt (P : Prepared) (path : Key) (members : List String) :=
  ∀ f ∈ P.nested, f.family.path = path → [f.family.name] ≠ members

end Silmaril.Logic.Lem.Datatype.Adapter

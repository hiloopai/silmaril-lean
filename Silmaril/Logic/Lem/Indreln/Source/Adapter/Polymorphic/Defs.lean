module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Thms

/-! # Parameter-independent nominal witnesses for a relation scheme -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic
open Core Generation
variable {n m : Nat} (s : Shape n m)

/-- A candidate layout for the existing nullary witness heads. Check
that weakening every candidate field back recovers its exact type. -/
def layout : Shape 0 m :=
  ⟨s.count, fun k =>
    let c := s.ctor k
    ⟨c.head, ⟨c.locals.arity, fun j => (c.locals.types j).subst fun _ => .bool⟩, c.count, c.child⟩⟩

def Fixed : Prop :=
  ∀ (k : Fin s.count) (j : Fin (s.ctor k).locals.arity),
    (((layout s).ctor k).locals.types j).subst Fin.elim0 = (s.ctor k).locals.types j

instance : Decidable (Fixed s) := by unfold Fixed; infer_instance

variable {s} {fields : Fin s.count → Type}

/-- Change only the shape index. Node tags, stored values and the
ordered child positions are unchanged. -/
def toLayout : {i : Fin m} → Tree s fields i → Tree (layout s) fields i
  | _, .node k xs sub => Tree.node (s := layout s) k xs (fun j => toLayout (sub j))

def fromLayout : {i : Fin m} → Tree (layout s) fields i → Tree s fields i
  | _, .node k xs sub => Tree.node (s := s) k xs (fun j => fromLayout (sub j))

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic

module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x

/-- Apply a function at a return control and preserve every active round. -/
def Machine.mapReturnForStructuralLaws {Store : Type u} {A : Type v} {B : Type w} {X : Type x}
    (p : Machine Store X A) (f : A → B) : Machine Store X B where
  inspect x := (p.inspect x).map f id

end Silmaril.Semantics.Brookes.Divergence

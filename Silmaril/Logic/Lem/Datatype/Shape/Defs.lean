module

public import Silmaril.Logic.Lem.Datatype.Defs

/-! # Finite observations of an ordered datatype declaration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Shape
variable {H : Header}

def fields (l : Layout H) := List.ofFn l.field

def body : Body H → (List String × List (List (Field H))) ⊕ (List String × List (Field H))
  | .variant names bs => .inl (names, List.ofFn (fields ∘ bs))
  | .record names fs => .inr (names, List.ofFn fs)

def shape (G : Datatype.Group H) := List.ofFn (body ∘ G.body)

end Silmaril.Logic.Lem.Datatype.Shape

module

public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
public import Silmaril.Logic.Lem.Pattern.Expression.Source

/-! # Bare names in the lexical scope of the original pattern -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Resolver
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F} {n : Nat}

/-- Locals shadow constructor names. Otherwise only a nullary head
can be a constructor in a bare name pattern. -/
def bindsName (R : Resolver M n) (l : Locals n) (x : Surface.Name) : Bool :=
  (l.lookup x.val).isSome || !((R.head? ⟨x,[]⟩).any fun h => h.arity == 0)

end Silmaril.Logic.Lem.Pattern.Resolver

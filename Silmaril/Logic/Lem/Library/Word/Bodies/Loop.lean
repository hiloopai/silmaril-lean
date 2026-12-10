module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Clauses

/-! # Reading a checked list recursion at the boolean element type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Elaboration Shallow

variable {base} {s : Representation.Shapes (Scalar.types base)} {t}

structure Loop (v : Site s t) (a : Ty 0) where
  binding : Recursion.Source.Binding
  signed : Bool
  lowered : (v.recur binding a signed).toOption.isSome
  element : (success _ lowered).val.1.elt = .bool

namespace Loop
variable {v : Site s t} {a : Ty 0} (c : Loop v a)

def term := v.folded c.binding a c.signed c.lowered

def clause (xs : List Bool) := Site.clause (success _ c.lowered).val c.element xs

/-- Read the original arms with the function name bound to the compiled
body. This follows from the spine compiler's structural descent proof. -/
theorem valid (xs : List Bool) : c.clause xs (v.eval c.term) :=
  Proofs.clause v _ a _ c.lowered c.element xs

end Loop
end Silmaril.Logic.Lem.Library.Word.Bodies

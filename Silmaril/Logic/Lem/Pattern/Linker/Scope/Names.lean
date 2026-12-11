module

public import Silmaril.Logic.Lem.Pattern.Expression.Source

/-! # Lexical pattern binders in scope order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Elaboration

/-- Discover names for the lexical pass, last binder first. The installation
pass compares the entire publication with the typed pattern scope. -/
def names (ns : Namespace) (pat : Surface.Pattern) : List String :=
  Expression.namesWith (fun x => (ns.constructorAt [x.val]).isNone) pat

end Silmaril.Logic.Lem.Pattern.Linker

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

namespace Silmaril.Logic.Lem.NameRestriction
open Elaboration

/-- Look up the constructor by its canonical key in the original variant.
An absent declaration is different from a constructor with no arguments. -/
def variantArity? (ns : Namespace) (k : Key) : Option Nat := do
  let .types ds ← ns.symbols.sources.lookup k | none
  ds.findSome? fun d => match d.body with
    | .variant cs => (cs.find? (fun c => k.getLast? == some c.1.val)).map (·.2.length)
    | _ => none

def nullary (ns : Namespace) (k : Key) : Bool := variantArity? ns k == some 0

def rowBinder (ns : Namespace) (ls : List String) (x : Surface.Name) : Bool :=
  ls.contains x.val || !(ns.constructorAt [x.val]).any (nullary ns)

def rowNames (ns : Namespace) (ls : List String) (p : Surface.Pattern) : List String :=
  Pattern.Expression.namesWith (rowBinder ns ls) p

end Silmaril.Logic.Lem.NameRestriction

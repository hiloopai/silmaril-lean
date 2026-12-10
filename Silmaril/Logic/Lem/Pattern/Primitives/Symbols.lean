module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Pattern.Primitives.Defs

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Primitives
open Core

deriving instance DecidableEq for Sym

def symbolEq : fragment.SymbolEq :=
  .ofDecidable (fun s => (inferInstance : DecidableEq (Sym s)))

theorem symbolEq_iff (s) (x y : Sym s) : (symbolEq s x y).isSome ↔ x = y :=
  Fragment.SymbolEq.ofDecidable_iff (F := fragment) _ s x y

end Silmaril.Logic.Lem.Pattern.Primitives

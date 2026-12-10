module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Sugar.Sets.Defs

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Sets
open Core

deriving instance DecidableEq for Sym

def symbolEq : fragment.SymbolEq :=
  .ofDecidable (fun s => (inferInstance : DecidableEq (Sym s)))

theorem symbolEq_iff (s) (x y : Sym s) : (symbolEq s x y).isSome ↔ x = y :=
  Fragment.SymbolEq.ofDecidable_iff (F := fragment) _ s x y

end Silmaril.Logic.Lem.Sugar.Sets

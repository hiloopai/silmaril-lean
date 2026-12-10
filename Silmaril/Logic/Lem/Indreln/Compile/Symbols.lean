module

public import Silmaril.Logic.Lem.Core.Library.Symbols
public import Silmaril.Logic.Lem.Indreln.Compile.Defs

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Compile
open Core

deriving instance DecidableEq for Quantifier

def quantifierEq : (⟨Quantifier⟩ : Fragment).SymbolEq :=
  .ofDecidable (fun s => (inferInstance : DecidableEq (Quantifier s)))

theorem quantifierEq_iff (s) (x y : Quantifier s) : (quantifierEq s x y).isSome ↔ x = y :=
  Fragment.SymbolEq.ofDecidable_iff (F := (⟨Quantifier⟩ : Fragment)) _ s x y

end Silmaril.Logic.Lem.Indreln.Compile

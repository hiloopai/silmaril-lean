module

public import Silmaril.Logic.Lem.Elaboration.Signature.Defs

/-! # Written class constraints and the underlying signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Source

def predicates (s : Surface.Scheme) := (s.quant.map (·.classes)).getD []

def withoutClasses (s : Surface.Scheme) : Surface.Scheme :=
  { s with quant := s.quant.map fun q => { q with classes := [] } }

end Silmaril.Logic.Lem.Classes.Source

module

public import Silmaril.Semantics.GraphFootprint.Defs
public import Silmaril.Semantics.FunctionBag.Footprint.Thms

@[expose] public section
namespace Silmaril.Semantics.GraphFootprint

open FunctionBag (DefinitionKey Import Export Wire)

variable {ABI Effect : Type}

/-- The existing bag check supplies the shape-wide obligations. Here the two
selected rows supply the boundary used by its per-binding compatibility test. -/
def bagPorts : Ports DefinitionKey (Import ABI Effect) (Export ABI Effect) Wire where
  definitionKey := DefinitionKey.symbol
  requirementKey := Import.symbol
  exportKey := Export.symbol
  requirementName := (·.cut.name)
  accepts := fun (i, e) => (FunctionBag.Binding.mk i e).Compatible ⟨[], [], [i], [e], []⟩
  edges := fun (i, e) => [(FunctionBag.Binding.mk i e).wire]
  hideExport := fun remaining e =>
    match e.cut.fromSite with
    | none => false
    | some site => !(remaining.any fun i => i.cut.fromSite == site)

end Silmaril.Semantics.GraphFootprint

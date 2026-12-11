module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Defs
public import Silmaril.Logic.Lem.Standard.Variant.Thms

/-! # Constructor equations for the Isabelle/HOL embedding -/

public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant

variable {ss : Elaboration.Sources} (d : Standard.Linked .isabelle ss)

theorem exported (g : Datatype.Adapter.Schema) (src : d.source.inputs.any (declares g))
    (ordinary : g.header.modulePath ≠ ["Machine_word"]) (unique : Unique d.prepared.groups g) :
    Exported d.development.world g :=
  Standard.Variant.exported d g src ordinary unique

abbrev exports? (expected : List Core.TypeCtor → Datatype.Adapter.Schema) :=
  Standard.Variant.exports? d expected

namespace Exported
export Standard.Variant.Exported (atSymbol)
end Exported

end Silmaril.Logic.Lem.ToIsabelle.Variant

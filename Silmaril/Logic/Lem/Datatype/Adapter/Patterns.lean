module

public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # Pattern hooks on the prepared datatype carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter

def Prepared.patternProfile (P : Prepared) : Pattern.Linker.Profile where
  Evidence := Views P
  observations v := v.observations
  extend v ns _ := v.covered ns

/-- Install automatic pattern views for all visible variants and records.
Clients with additional observations can combine the underlying views directly. -/
def Prepared.withPatterns (P : Prepared) (t : Surface.Target) :
    Elaboration.Adapter ((P.rules t).union (Pattern.Linker.rulesWith P.patternProfile t P.types) rfl)
      P.types :=
  Pattern.Linker.attach (P.adapter t) P.patternProfile (fun i => P.views i)

end Silmaril.Logic.Lem.Datatype.Adapter

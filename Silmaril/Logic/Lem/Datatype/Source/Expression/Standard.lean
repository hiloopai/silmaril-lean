module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Read
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Access the datatype operations in the combined Standard policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Elaboration

def standardRuntime {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (w : World) (hr : w.rules = some r)
    (hd : w.types = p.types) : Adapter.Runtime p.groups w :=
  let part := p.casePart (p.syntaxPart (p.expressionPart.trans inc))
  let views := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans part
  let data := (Component.left (a := p.groups.rules t) (b := Numeric.Adapter.rules t p.types) rfl).trans views
  ⟨t, r, hr, hd, hd.symm ▸ data⟩

end Silmaril.Logic.Lem.Datatype.Source.Expression

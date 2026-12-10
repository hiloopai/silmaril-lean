module

public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs
meta import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Qualified families on the standard linker's prepared datatype model -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration
open Elaboration (Component Check Sources)

private def component {t} (p : Standard.Prepared t) :
    Component (Adapter.rules t p.types) p.syntaxRules p.types :=
  let h₁ : (p.groups.rules t).target = (Adapter.rules t p.types).target := rfl
  let h₂ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let h₃ : (p.viewRules.union _ h₂).target = (Sugar.Adapter.standardRules t p.sets p.sugar).target := rfl
  ((Component.right h₁).trans (.left h₂)).trans (.left h₃)

/-- Extend the existing expression adapter, including its pattern views,
class inventory and primitive interpretations. -/
private def expressions {t} (p : Standard.Prepared t) :=
  let h : p.syntaxRules.target = (Classes.Adapter.rules t).target := rfl
  let hc : p.coreRules.target = p.termRules.target := rfl
  let num := ((component p).trans (.left h)).trans (.right hc)
  let cls := (Component.right (D := p.types) h).trans (.right hc)
  extend p.expressions num cls p.vectors.symm

public def run (t : Surface.Target) (src : Sources) : Check (List Bool) :=
  (Elaboration.parseSources src).bind fun fs => (Standard.prepare t fs).bind fun p =>
    let directives := (Directives.Linker.adapter t p.types).combine
      (Directives.Linker.BooleanTokens.adapter t p.types) rfl
    let a := (expressions p).combine directives rfl
    (Elaboration.linkFilesWith _ _ a.hooks fs).map fun dev => dev.claims.map Elaboration.Claim.run

private def nominal := "
  type box ''w 'a = Box of vector 'a ''w
  type payload 'a ''w = box ''w 'a
  class (Select 'a) val keep : 'a -> bool end
  default_instance forall 'a. (Select 'a) let keep x = false end
  instance (Select bool) let keep b = b end
  val pack : forall 'a ''n. Select 'a; ''n >= 1 => vector 'a ''n -> payload bool 1
  let pack v = Box [|keep v.[0]|]
  val read : payload bool 1 -> bool
  let read b = match b with Box v -> v.[0] end
  val allBoxes : forall ''w. box ''w bool -> bool
  let allBoxes b = keep b
  assert readBack : read (pack [|true;false|])
  assert rejectBox : allBoxes (Box [|true;true|])"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t [("data.lem", nominal)]).toOption == some [true, false] &&
  !(run t [("data.lem", nominal.replace "payload bool 1" "payload bool 2")]).isOk

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Integration

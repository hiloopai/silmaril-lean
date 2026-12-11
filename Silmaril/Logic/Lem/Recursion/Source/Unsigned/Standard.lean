module

public import Silmaril.Logic.Lem.Recursion.Source.Standard

/-! # Supplying a recursive typing proposal at an original Standard job -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Unsigned
open Elaboration (Component Hooks Scope)

/-- Retain the prepared policy, planner and expression checker. The
supply sees the lexical scope and located declaration. On a mutual
installation, an explicit proposal must pass even if inference would
have found another one. Return `none` to use the ordinary hooks. -/
def hooks {t} (p : Lem.Standard.Prepared t) (supply : Scope → Surface.Decl → Option Schemes) :
    Hooks (some p.rules) p.types :=
  let core := (Component.left (a := p.coreRules) (b := p.termRules) rfl).trans p.expressionPart
  let lists := (Component.right (a := Library.Adapter.rules t p.types)
    (b := (Library.Lists.rules t).union (policy t) rfl) rfl).trans core
  let recs := (Component.right (a := Library.Lists.rules t) (b := policy t) rfl).trans lists
  let old := p.hooks
  { old with installKeys w hr hd s d pub go :=
    match src : d.val with
    | .value (.recursive ..) =>
      match if pub.values.length > 1 then supply s d else none with
      | some adds => some ((installUnsigned recs.rules w hr s d pub src (some adds)).map Elaboration.Installation.checked)
      | none => old.installKeys w hr hd s d pub go
    | _ => old.installKeys w hr hd s d pub go }

end Silmaril.Logic.Lem.Recursion.Source.Unsigned

module

public import Silmaril.Logic.Lem.Pattern.Partial.Check
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Opt in on an existing Standard carrier table -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Prepared
open Core Elaboration

variable {t : Surface.Target} (p : Prepared t)

def pointRules := Pattern.Partial.rules p.patterns p.rules

/-- The handlers for explicit matches use the same nominal, scalar and
collection imports as Standard, even after further policy composition. -/
def pointAdapter : Adapter p.pointRules p.types := fun r part =>
  let std := (Pattern.Partial.component p.patterns p.rules p.types).trans part
  let expr := p.expressionPart.trans std
  let casesPart := p.casePart (p.syntaxPart expr)
  let eq : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let pat := (Component.right eq).trans casesPart
  let owner := (Component.left eq).trans casesPart
  let core := (Component.left (a := p.coreRules) (b := p.termRules) rfl).trans expr
  let scalar := (Component.left (a := Library.Adapter.rules t p.types)
    (b := (Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl).trans core
  let lib := (Component.right (a := siteRules t) (b := p.libraryRules) rfl).trans (p.cataloguePart.trans std)
  let coll := (Component.right (a := p.printerRules.union p.wordRules p.selected.symm)
    (b := Library.Collections.rules p.collections t) rfl).trans lib
  let extra := Pattern.Partial.hooks part fun w hr hd =>
    (Pattern.Linker.imports pat hr hd,
      { p.stringViews scalar owner w hr hd with sets? := p.setPatterns coll w hr hd })
  extra.orElse (p.adapter r std)

def pointHooks := p.pointAdapter.hooks

end Silmaril.Logic.Lem.Standard.Prepared

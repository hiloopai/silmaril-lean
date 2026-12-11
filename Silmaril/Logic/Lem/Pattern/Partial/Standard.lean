module

public import Silmaril.Logic.Lem.Pattern.Partial.Check
public import Silmaril.Logic.Lem.Pattern.Partial.Function.Check
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Opt in on an existing Standard carrier table -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Prepared
open Core Elaboration

variable {t : Surface.Target} (p : Prepared t)

def pointRules := Pattern.Partial.rules p.patterns p.rules

/-- The handlers for explicit matches use the same nominal, scalar and
collection imports as Standard, even after further policy composition. -/
def patternImports {r} (std : Component p.rules r p.types) (w : World)
    (hr : w.rules = some r) (hd : w.types = p.types) :
    Pattern.Linker.Imports w.frame × p.patterns.Evidence w.frame :=
  let expr := p.expressionPart.trans std
  let casesPart := p.casePart (p.syntaxPart expr)
  let eq : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let pat := (Component.right eq).trans casesPart
  let owner := (Component.left eq).trans casesPart
  let scalar := p.scalarPart expr
  let lib := (Component.right (a := siteRules t) (b := p.libraryRules) rfl).trans (p.cataloguePart.trans std)
  let coll := (Component.right (a := p.printerRules.union p.wordRules p.selected.symm)
    (b := Library.Collections.rules p.collections t) rfl).trans lib
  (Pattern.Linker.imports pat hr hd,
    { p.classViews (p.classPart.trans expr) scalar owner w hr hd with sets? := p.setPatterns coll w hr hd })

def pointOver {q} (inc : Component p.rules q p.types) (prior : Adapter q p.types) :
    Adapter (Pattern.Partial.rules p.patterns q) p.types := fun r part =>
  let base := (Pattern.Partial.component p.patterns q p.types).trans part
  (Pattern.Partial.hooks part (p.patternImports (inc.trans base))).orElse (prior r base)

def pointAdapter : Adapter p.pointRules p.types :=
  p.pointOver (.refl _) p.adapter

def pointHooks := p.pointAdapter.hooks

/-- Opt in to a point on a parameter miss. Explicit matches still
require coverage, and local bindings require a hit. -/
def parameterRules := Pattern.Partial.Parameter.rules p.patterns p.rules

def parameterOver {q} (inc : Component p.rules q p.types) (prior : Adapter q p.types) :
    Adapter (Pattern.Partial.Parameter.rules p.patterns q) p.types := fun r part =>
  let base := (Pattern.Partial.Parameter.component p.patterns q p.types).trans part
  (Pattern.Partial.Parameter.hooks part (p.patternImports (inc.trans base))).orElse (prior r base)

def parameterAdapter : Adapter p.parameterRules p.types :=
  p.parameterOver (.refl _) p.adapter

def parameterHooks := p.parameterAdapter.hooks

/-- Opt in only for nonempty `function` expressions. This can be
composed independently of explicit matches and lambda parameters. -/
def functionRules := Pattern.Partial.Function.rules p.patterns p.rules

def functionOver {q} (inc : Component p.rules q p.types) (prior : Adapter q p.types) :
    Adapter (Pattern.Partial.Function.rules p.patterns q) p.types := fun r part =>
  let base := (Pattern.Partial.Function.component p.patterns q p.types).trans part
  (Pattern.Partial.Function.hooks part (p.patternImports (inc.trans base))).orElse (prior r base)

def functionAdapter : Adapter p.functionRules p.types :=
  p.functionOver (.refl _) p.adapter

def functionHooks := p.functionAdapter.hooks

end Silmaril.Logic.Lem.Standard.Prepared

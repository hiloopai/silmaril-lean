module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Defs

/-! # Reconstruct expressions with the linked Standard operations and views -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Elaboration Reconstruction.Expression
open Silmaril.Logic.Lem.Standard (Prepared)

variable {target : Surface.Target} (p : Prepared target) {r : Rules}
    (inc : Component p.rules r p.types) (w : World) (hr : w.rules = some r) (hd : w.types = p.types)

def component : Component (Adapter.standardRules target p.sets p.sugar) r p.types :=
  (Component.right (a := p.viewRules.union (Pattern.Linker.rulesWith p.patterns target p.types) rfl)
    (b := Adapter.standardRules target p.sets p.sugar) rfl).trans (p.syntaxPart (p.expressionPart.trans inc))

/-- Recover the unnamed operations and the same constructor, field,
string and vector views. By default, use the predicates already selected
by the link. A missing do arm requires an explicit symbol. -/
def kit (full : Option (@Full w.types _ w.runtime) := none)
    (miss : Option (w.frag.Const arbitraryScheme) := none) : Adapter.Kit w.frame p.sugar.views :=
  let v := (p.patternImports inc w hr hd).2
  let seed := includeThrough ((component p inc).includes hr hd) (Basis.onSelf (Adapter.seedModel p.sets))
  let basic := (Pattern.Partial.Linked.Image.basicPart p).trans inc
  let logical := (Lem.Standard.predicateMap p.predicates?).map (Lem.Standard.fullThrough (basic.includes hr hd))
  let k := Adapter.worldKit (views := p.sugar.views) w hr hd p.sets seed logical
  { k with observations := v.observations, views? := some ⟨v, rfl⟩,
           full? := full.orElse fun _ => k.full?, arbitrary? := miss }

variable (ns : Namespace) (ps : List String)

def standard (full : Option (@Full w.types _ w.runtime) := none)
    (miss : Option (w.frag.Const arbitraryScheme) := none) :=
  letI := w.types
  let k := kit p inc w hr hd full miss
  letI := k.observations
  propose w (p.sugar.config w.frame ns ps k)

include inc hr in
theorem standard_licensed (k : Adapter.Kit w.frame p.sugar.views) :
    letI := w.types
    letI := k.observations
    let cfg := p.sugar.config w.frame ns ps k
    Licensed w ns (code cfg) (ready cfg) :=
  licensed (target := target) (p := p.sugar) k hr (component p inc).rules

end Silmaril.Logic.Lem.Sugar.Source.Meaning

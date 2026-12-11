module

public import Silmaril.Logic.Lem.Pattern.Source.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Read
public import Silmaril.Logic.Lem.Pattern.Partial.Standard

/-! # Reading pattern nodes with Standard's installed views -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Elaboration Reconstruction.Expression

variable {target : Surface.Target} (p : Standard.Prepared target) {r : Rules}
  (inc : Component p.rules r p.types) (w : World) (hr : w.rules = some r) (hd : w.types = p.types)
  (ns : Namespace) (ps : List String)

def resolver :=
  let lib := p.patternImports inc w hr hd
  p.patterns.resolver lib.2 lib.1 ns ps

/-- Use the composed expression checker only to suggest subterms.
The reader still visits every original RHS, including shadowed arms. -/
def standard (hooks : Hooks (some r) p.types) (fuel := 256) :
    Read.Proposer w (code (R := resolver p inc w hr hd ns ps) (w.listsIncludes hr rfl)) strict :=
  propose _ _ (Linker.lower (synthUsing w (hooks.expressionGroup w hr hd) ns ps fuel))

/-- Composition may add rules and primitive imports without weakening
the per-node proof of priority and coverage. -/
theorem standard_licensed :
    Licensed w ns (code (R := resolver p inc w hr hd ns ps) (w.listsIncludes hr rfl)) strict :=
  let part := p.casePart (p.syntaxPart (p.expressionPart.trans inc))
  let pat := (Component.right (a := p.viewRules) (b := Linker.rulesWith p.patterns target p.types) rfl).trans part
  licensed pat.rules hr (p.patternImports inc w hr hd).1 (p.patternImports inc w hr hd).2 _

end Silmaril.Logic.Lem.Pattern.Source

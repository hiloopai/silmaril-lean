module

public import Silmaril.Logic.Lem.Numeric.Class.Adapter
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Opt-in numeric class support with Standard's carriers and all its other hooks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Elaboration (Component)

variable {t : Surface.Target} (p : Standard.Prepared t)

def policy := p.rules.union (rules t) p.classes.rules.1.symm
def part : Component (rules t) (policy p) p.types := .right (b := rules t) p.classes.rules.1.symm
def base : Component p.rules (policy p) p.types := .left (b := rules t) p.classes.rules.1.symm

def standard : Elaboration.Adapter (policy p) p.types := fun r j =>
  (hooks ((part p).trans j)).orElse (p.adapter r ((base p).trans j))

end Silmaril.Logic.Lem.Numeric.Class

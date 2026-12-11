module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Install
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
  let i := (base p).trans j
  let cls := (part p).trans j
  let payload : Adapter.Constrained.Payload t r p.types :=
    ⟨_, p.scalarPart (p.expressionPart.trans i), p.scalars.eq_types.symm⟩
  let families := Qualified.hooks cls (p.numericPart.trans i) p.vectors.symm
    (fun _ hr hd _ go => payload.read (p.classes.trans i) hr hd go 512)
    (fun _ hr => some (Adapter.Constrained.site (p.classes.trans i) (p.qualifiedPart.trans i) hr))
  (hooks cls).orElse (families.orElse (p.adapter r i))

end Silmaril.Logic.Lem.Numeric.Class

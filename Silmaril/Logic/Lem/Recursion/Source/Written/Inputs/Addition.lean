module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Defs

/-! # Check the actual embedding for a saved recursive definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
open Core Elaboration
variable {w v : World} (k : Elaboration.Key)

theorem added {sc} (u : Elaboration.Body w.frag sc) (fresh : w.lookup k = none) (g : Option (Shape.Scheme sc)) :
    Added w (w.extend k sc u g).frame Hom.left k := by
  refine ⟨fresh, ?_, sc, congrArg (Option.map Sigma.fst) (ite_eq_left rfl), HEq.rfl⟩
  simp only [World.frame, World.extend, World.extendAt, ↓reduceDIte]; rfl

/-- Standard installs a fold by a definition, optionally followed
by a dictionary note. Other extension shapes require separate evidence. -/
def addition? {w v : World} (e : Extension w v) : Option (PLift (Added w v.frame e.hom k)) :=
  match w, v, e with
  | _, _, .add _ j _ u fresh g =>
    if h : j = k then some ⟨h ▸ added j u fresh g⟩ else none
  | _, _, .comp f (.note ..) => addition? f
  | _, _, _ => none

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs

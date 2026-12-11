module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Scheduling.Isolation.Defs

/-! # Agreement on a named fragment of two Lem developments -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration Elaboration.Scheduling.Isolation

/-- The maps preserve canonical lookups and the intrinsic syntax of lists,
pairs and conditionals. Only the mapped symbols have to agree. -/
def AgreesOn (u l r : World) : Prop :=
  ∃ (f : ScopeMap u l) (g : ScopeMap u r),
    (Development.runtime l).reduct f.hom = (Development.runtime r).reduct g.hom

end Silmaril.Logic.Lem.CrossTarget

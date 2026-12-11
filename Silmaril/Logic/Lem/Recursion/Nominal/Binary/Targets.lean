module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Terms
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Binary.Targets

/-! # Both source equations in the induced HOL and Isabelle models -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration

theorem Linked.targets {t r fs k} {p : Standard.Prepared t} {b : DevelopmentWith r p.types fs}
    {cls : Component (Classes.Adapter.rules t) r p.types}
    (x : Linked p.groups b cls k) (std : Component p.rules r p.types) :
    letI := b.world.types
    ClosedTargets (x.ops.sides (constructorsOf p std b x.h).hom x.fn.sym) b.world.runtime :=
  Methods.Proofs.targets x.ops x.h _ _ x.equations

end Silmaril.Logic.Lem.Recursion.Nominal.Binary

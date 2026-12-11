module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order

import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Order

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss}

theorem selected {owner R rows ts n b} (ok : Ordered d owner R rows)
    (src : InSources d.source.inputs [owner] (.claim .assertion ts n b))
    (sel : Elaboration.selected t (claimTargets .assertion ts)) :
    ∃ xs ∈ rows, R n.val xs ∧ ∀ m : Shallow.NamedClaim d.development [owner,n.val], m.claim.source = b :=
  Proofs.selected ok src sel

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order

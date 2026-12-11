module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Whole
public import Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Read
public import Silmaril.Logic.Lem.Standard.Thms

import Silmaril.Proofs.Logic.Lem.Indreln.Source.Sized.Standard

/-! # Opt into sized predicates on a prepared Standard development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Elaboration (Rules Hooks Component)
variable {t : Surface.Target} (p : Standard.Prepared t) (L : Dialect p.types)

def rules : Rules := (policy L t).union p.rules rfl

noncomputable def over (supply : Supply L t (rules p L)) : Hooks (some (rules p L)) p.types :=
  (hooks (Component.left (D := p.types) (a := policy L t) (b := p.rules) rfl).rules supply).orElse
    (p.adapter _ (Component.right (a := policy L t) (b := p.rules) rfl))

/-- The two relation planners publish into disjoint tables. -/
theorem owns_standard : Owns L (rules p L) := Proofs.owns_standard p L

end Silmaril.Logic.Lem.Indreln.Source.Sized

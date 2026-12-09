module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Preorder.Defs

/-! # Runs in the preorder pending-request model

`orun d ρ` runs an exact LetCase derivation over a preordered signature
`PSig K P src trg` in `preModel`. There, a primitive answers with the
own-labelled traces of every primitive below it.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Ordered.Preorder (PSig preModel)

variable {K : Type} {P : K → Type} {α : Type} {src trg : K → Ty α} [∀ k, Preorder (P k)]

/-- Run an exact derivation in the preorder pending-request model. -/
def orun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (PSig K P src trg) n} {A : Ty α}
    (d : Derivation (PSig K P src trg) Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (Val α) β) :
    Obs α (PSig K P src trg) (Val α A) :=
  d.denote (Val α) preModel (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop

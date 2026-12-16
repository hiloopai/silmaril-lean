module

public import Silmaril.SSA.HavocDerivations.Response.Defs

/-!
# Opening the name in a concurrent allocation

Neel Krishnaswami's concurrent equations §4.8 and L1. These terms
use the original standard signature. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public noncomputable section

namespace SSA.HavocAllocation

open Ref SSA.Std HavocDerivations

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {k : sig.LTy}

/-- Supply a heap part, ignoring the unit response. -/
def supply (P : Assn (model A) Γ) (s : CTm (thr A) Γ k .reg) : CTm (thr A) Γ k .reg :=
  .inhale .unit P.wk s.wk

/-- The address is the newest variable. Closing this body with `CTm.new`
keeps the address private until it is passed to the suffix. -/
def body (p : Placement) (Q : Assn (model A) Γ) (w : Tm sig .pure Γ (.base .val))
    (r : CTm (thr A) (.base .loc :: Γ) k .reg) : CTm (thr A) (.base .loc :: Γ) k .reg :=
  let cell := pt (.var .z) w.wk
  match p with
  | .before => CTm.havoc Q.wk (supply cell r)
  | .after => supply cell (CTm.havoc Q.wk r)
  | .both => CTm.havoc Q.wk (supply cell (CTm.havoc Q.wk r))

end SSA.HavocAllocation

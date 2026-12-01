module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example.Defs

/-! # Spines of different lengths and arguments

This reuses the signature of `Spine.Example`. Each program returns its last
reply, a pure leaf.
- `askOnly` runs `r₀ ← ask()`.
- `relayReply` runs `r₀ ← ask(); r₁ ← relay(r₀)`.
- `relayInput` runs `r₀ ← ask(); r₁ ← relay(x)`.

None of them binds a pure query.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Spine.Example

/-- `r₀ ← ask()`. -/
def askSpine : Spine RelayOp oneAtom := .step .ask .unit .done

/-- `r₀ ← ask(); r₁ ← relay(x)`. -/
def relayInputSpine : Spine RelayOp oneAtom :=
  .step .ask .unit (.step .relay (.var 1 () rfl) .done)

def askOnly : Sched RelayOp askSpine := .step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0)

def relayReply : Sched RelayOp spine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0))

def relayInput : Sched RelayOp relayInputSpine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0))

/-- Return the newest reply. -/
def lastReply {n : Nat} {Δ : BoundCtx (Ty Unit) (n + 1)} (h : Δ.get 0 = .base ()) :
    Derivation RelayOp Γ₀ Δ (.bv 0) (.base ()) :=
  varDerivation 0 h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SpineAlign.Example

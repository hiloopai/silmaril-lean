module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Defs

/-! # A request whose reply never arrives

`ask : unit → atom`, `halt : atom → empty` and `relay : atom → atom` are
requests. The reply of `halt` has the empty type, so nothing after a `halt`
is observable, although the `halt` request itself is. Every program returns
`()`.
- `haltRelay`: `r₀ ← ask(); halt(r₀); relay(r₀)`.
- `haltOnly`: `r₀ ← ask(); halt(r₀)`.
- `haltInput`: `r₀ ← ask(); halt(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive HaltOp where
  | ask
  | halt
  | relay
  deriving DecidableEq

instance : HasTy HaltOp (Ty Unit) where
  src
    | .ask => .unit
    | _ => .base ()
  trg
    | .halt => .empty
    | _ => .base ()

instance : HasEff HaltOp Bool where
  eff _ := true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `r₀ ← ask(); halt(r₀); relay(r₀)`. -/
def haltRelaySpine : Spine HaltOp oneAtom :=
  .step .ask .unit (.step .halt (.var 0 () rfl) (.step .relay (.var 1 () rfl) .done))

/-- `r₀ ← ask(); halt(r₀)`. -/
def haltOnlySpine : Spine HaltOp oneAtom :=
  .step .ask .unit (.step .halt (.var 0 () rfl) .done)

/-- `r₀ ← ask(); halt(x)`. -/
def haltInputSpine : Spine HaltOp oneAtom :=
  .step .ask .unit (.step .halt (.var 1 () rfl) .done)

def haltRelay : Sched HaltOp haltRelaySpine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (Fin.elim0 : Fin 0 → _)
    (.step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0)))

def haltOnly : Sched HaltOp haltOnlySpine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0))

def haltInput : Sched HaltOp haltInputSpine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0))

/-- A context whose only slot is empty: no input can be supplied. -/
abbrev deadInput : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc .empty

/-- `ask()` at the dead input. -/
def askDeadSpine : Spine HaltOp deadInput := .step .ask .unit .done

def askDead : Sched HaltOp askDeadSpine := .step (Fin.elim0 : Fin 0 → _) (.final Fin.elim0)

/-- No request at the dead input. -/
def noneDead : Sched HaltOp (Spine.done (Δ := deadInput)) := .final Fin.elim0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example

/-! # A request whose reply never arrives

`halt : atom → empty` is a request with an empty reply type.
- `dead_equiv` and `dead_valid`: `ask(); halt(r₀); relay(r₀)` and
  `ask(); halt(r₀)` are natively equal, hence valid-equal. Their spines differ
  after the shared `halt(r₀)`, whose continuation is dead.
- `dead_arg_ne`: `ask(); halt(r₀); relay(r₀)` and `ask(); halt(x)` are
  separated, since the last observable request differs in its argument. This
  is derived from `agree_of_validAt` without any inhabitance hypothesis.
- `complete`: `spines_iff_dead` for the first pair, with any pure
  product-calling leaves.
- `initial_dead`: at an input context with an empty slot, a program issuing
  `ask()` and a program issuing nothing are natively equal.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example

open LocallyNameless (AbortEquiv Derivation Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem dead_equiv :
    AbortEquiv false Γ₀ oneAtom (haltRelay.term oneAtom (.id _) .unit)
      (haltOnly.term oneAtom (.id _) .unit) .unit :=
  ExampleProofs.dead_equiv

theorem dead_valid :
    ValidAt false (haltRelay.derivation oneAtom (.id _) (.unit (Φ := HaltOp)))
      (haltOnly.derivation oneAtom (.id _) (.unit (Φ := HaltOp))) :=
  Stop.Pure.validAt_of_abortEquiv _ _ dead_equiv

theorem dead_arg_ne :
    ¬ ValidAt false (haltRelay.derivation oneAtom (.id _) (.unit (Φ := HaltOp)))
      (haltInput.derivation oneAtom (.id _) (.unit (Φ := HaltOp))) :=
  ExampleProofs.dead_arg_ne

theorem complete {body : Tm Empty HaltOp 4} {body' : Tm Empty HaltOp 3} {D : Ty Unit}
    (d : Derivation HaltOp Γ₀ (haltRelay.bodyCtx oneAtom (.id _)) body D)
    (d' : Derivation HaltOp Γ₀ (haltOnly.bodyCtx oneAtom (.id _)) body' D)
    (hp : Pure (false : Bool) body) (hc : ProdCalls (α := Unit) false body)
    (hp' : Pure (false : Bool) body') (hc' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (haltRelay.term oneAtom (.id _) body)
        (haltOnly.term oneAtom (.id _) body') D ↔
      ValidAt false (haltRelay.derivation oneAtom (.id _) d) (haltOnly.derivation oneAtom (.id _) d') :=
  spines_iff_dead ExampleProofs.pureSum ExampleProofs.haltRelay_effectful
    ExampleProofs.haltOnly_effectful haltRelay haltOnly (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) d d' hp hc hp' hc'

theorem initial_dead :
    AbortEquiv false Γ₀ deadInput (askDead.term deadInput (.id _) .unit)
      (noneDead.term deadInput (.id _) .unit) .unit :=
  ExampleProofs.initial_dead

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Example

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example

/-! # Two requests, the second keyed on the first reply

The shared spine is `r₀ ← ask(); r₁ ← relay(r₀)`. The schedule `early` runs
`find(x)` before `ask`, and `between` runs it between the requests. Both run
`find(r₁)` at the end.

- `complete`: `spine_iff` for the two schedules, with any product-calling
  bodies.
- `x_equiv`: sending the payload of `find(x)` is natively equal under both
  schedules.
- `r_ne_x`: sending the payload of `find(r₁)`, which is keyed on the relayed
  reply, in `early` is separated from sending the payload of `find(x)` in
  `between`. The proof fixes one admissible choice for the whole run,
  cancels both requests in that model, and finds `input 5` against
  `input 6`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem complete {body body' : Tm Empty RelayOp 5} {D : Ty Unit}
    (d : Derivation RelayOp Γ₀ earlyCtx body D) (d' : Derivation RelayOp Γ₀ betweenCtx body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (early.term oneAtom (.id _) body)
        (between.term oneAtom (.id _) body') D ↔
      ValidAt false (early.derivation oneAtom (.id _) d) (between.derivation oneAtom (.id _) d') :=
  spine_iff ExampleProofs.pureSum ExampleProofs.spine_effectful early between
    ExampleProofs.all_good d d' hb hb'

theorem x_equiv :
    AbortEquiv false Γ₀ oneAtom (early.term oneAtom (.id _) (sendAt (3 : Fin 5)))
      (between.term oneAtom (.id _) (sendAt (2 : Fin 5))) .unit :=
  ExampleProofs.x_equiv

theorem r_ne_x :
    ¬ ValidAt false (early.derivation oneAtom (.id _) (sendAtDerivation (Δ := earlyCtx) 0 rfl))
      (between.derivation oneAtom (.id _) (sendAtDerivation (Δ := betweenCtx) 2 rfl)) :=
  ExampleProofs.r_ne_x

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example

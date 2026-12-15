module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffAlg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Eff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: its effect algebra (notes/concurrent/syntax.md 1.5)

* `Std.actFx`: the predicates of each action.  `read` has `ro`, `det` and `nb`; `write`, `alloc` and
  `free` have `det` and `nb`; the choice of the scheduler has `nb`.
* `Std.eff`: the `Ref.CEffAlg` of the standard model.  An effect is its meaning, an `Fx`: the three
  predicates.  `·`, `∨` and `∥` are the conjunction of the predicates, and `ε ≤ ε'` is that every
  predicate of `ε'` holds of `ε`.  The generators have the predicates that (F8) allows.

What the laws of `CEffAlg` ask: a predicate of a composite holds of its parts, which holds of a
conjunction; `ro` of an action only if it is read-only and `det` only if it is deterministic,
which is `readOnly_read` and the four `deterministic_…` of `Std/Specs.lean`; and the table of (F8)
for the generators, which is the choice made here.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The predicates of each action. -/
def actFx : SEOp → Fx
  | .read => Fx.one
  | .write => Fx.detNb
  | .alloc => Fx.detNb
  | .free => Fx.detNb
  | .ch => ⟨False, False, True⟩

end Std

end SSA

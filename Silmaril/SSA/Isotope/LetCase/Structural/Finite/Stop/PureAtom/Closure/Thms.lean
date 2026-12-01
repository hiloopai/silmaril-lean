module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure

/-! # Rank-free completeness at any depth

`ctl_iff` compares two independently given programs. Each is a finite
control tree of fixed pure case tests and effectful requests, in any
interleaving and at any depth, ending in returns. The two trees may differ
arbitrarily: in test order, omitted and repeated tests, keys over earlier
slots, request arguments, and stopping depths. No freshness, rank or
avoidance condition is assumed.

The proof (`ClosureProofs.main`) is a reflection under a typed path closure
`c`. The closure records the enclosing cases with their other branches, the
request binders, the pinned keys `c.path`, and their known values `c.kn`.
Its statement: if two subtrees have equal runs at every separated
environment and admissible choice compatible with `c.path`, then the two
closed programs are natively equal. This is a whole-program equality, not
an equality of open leaves. It is proved by induction on the number of case
nodes, then of requests.
- **Pruning under the closure** (`PCtx.read`, `PCtx.prune`). A subtree is
  natively, under the closure, its one-round pruning at the closure's known
  keys. This uses `nodeP_left`/`right` at every enclosing case,
  `termP_termQ` and `termQ_rnd`. If a round removes a node, the comparison
  restarts on the smaller tree.
- **Run transfer** (`PCtx.desc`). Native equality of closed programs gives
  equal runs at the hole on the path: pins steer the cases, and requests
  are cancelled at the hole's replies.
- **New common-basis cases** (`node_case`). Once neither tree prunes, every
  case key avoids every pin. A case key of one program is inserted around
  the other by `case_insert`, and both children are compared under the
  extended closure. Its known keys include the new pin even when only one
  side tested it, so descendants are re-pruned at it.
- **Requests.** Matching heads are compared in one compatible admissible
  choice and cancelled across the reply. A return against a request
  differs. Two returns are compared as pure product-calling bodies. An
  empty context collapses natively, keeping the request above it.

Case keys are symbols over the current context, so a key may use any atom
payload of an earlier case in the same segment (see `Frag.Example`). Not
covered: keys that are not symbols, such as nested calls or variables of sum
or product type.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Rank-free completeness for test/request/return trees of any depth.** -/
theorem ctl_iff (hps : PureSum (α := α) (Φ := Φ) pe) (X Y : ControlTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : X.RetOK pe F) (rY : Y.RetOK pe G) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe (X.derivation F) (Y.derivation G) :=
  ClosureProofs.ctl_iff hps X Y F G hX hY rX rY

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg

/-! # Test segments around requests, to any finite depth

`deep_iff` compares two independently given programs of the same depth `k`.
Each is a test tree of fixed pure tests over its input, with leaves of kit
`segKit pe k`:
- at depth `k + 1`, a leaf is one effectful request (`ReqStep`), whose
  argument may use earlier payloads and replies, followed by its own next
  segment of fixed pure tests over the reply, whose leaves have depth `k`;
- at depth `0`, a leaf is a terminal request spine (`SpineLeaf`).

The two programs may differ in test order, omitted tests, stopping points
and request arguments, in every segment. Every segment after a request must
use keys that mention its reply (`UsesTop`). This freshness is preserved by
renaming, and discharges path-distinctness. Valid equality then equals
native equality. No nonaliasing of distinct keys, no reply inhabitance and
no replay, reflection or alignment premise is assumed.

The proof is by induction on `k`, generic over a residual kit with two
properties.
- **Lawful**: renaming commutes with the term and preserves `ok`.
- **Reflects**: below any path, `ok` residuals with equal runs in every
  compatible admissible model are natively equal.

Two lemmas lift these properties.
- **Common-basis replay keeps residuals.** A segment is replayed into a
  common basis by insertion, contraction and pruning. Its residuals are
  carried through every renaming as residuals of the same kit, with `ok`
  preserved.
- **Request steps reflect.** At a reachable common-basis leaf, take one
  compatible admissible choice.
  - Compare the two pending request heads in that choice.
  - Cancel in the same choice across the child's reply.
  - Recurse at the child context, under the extended path.
  - A leaf without environment collapses natively.
  At depth `0`, terminal spines reflect by the spine result.

Restrictions:
- **Equal depth (synchronized cut).** Both programs have the same depth `k`,
  so every path issues exactly `k` segment requests before its terminal
  spine. A request step is only compared with a request step, so no
  request-versus-terminal discrimination is needed or assumed: terminal
  spines may themselves issue requests.
- **Fixed tests.** Each segment is a fixed test tree, whose keys are given
  in advance over its entry context. Adaptive tests keyed by payloads
  selected within the same segment are not covered.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Completeness for test segments around requests, at any finite
depth.** -/
theorem deep_iff (hps : PureSum (α := α) (Φ := Φ) pe) (k : Nat) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (segKit (C := C) pe k)) (F' : T'.LFill (segKit (C := C) pe k))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) :=
  DeepSegProofs.deep_iff hps k T T' F F' hP hP' hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg

/-! # Different test segments around a request

`twoseg_iff` compares two independently given programs, each built from:
- a first segment of fixed pure tests over the input;
- at each of its leaves, its own effectful request, whose argument may use
  the selected payloads;
- a second segment of fixed pure tests over the leaf context and the reply,
  ending in its own terminal request spines.

The two programs may differ in test order, omitted tests and stopping
points, in both segments. The second segment's keys must mention the reply
(`ReqLeaf.OK`), which discharges path-distinctness: such a key is never a
pinned key carried across the reply binder. Valid equality then equals
native equality. No nonaliasing of distinct keys and no reply inhabitance
is assumed.

The proof has three steps.
- **First segment.** Both programs' first segments are replayed natively
  into one common basis, with arbitrary residuals. The request leaves are
  carried through every renaming.
- **Each basis leaf.** Under the path premise, take a compatible model at a
  separated environment.
  - Compare the two pending request heads, and recover the symbolic argument
    by separated key injectivity.
  - Cancel at the child's own reply, extending the path by an unpinned step.
  - A leaf without environment collapses natively.
- **Second segment.** It is compared on the child context, with no query
  hoisted through the request. The two test trees are replayed into a
  common basis there, and the shared basis tree reflects under the extended
  path (`basis_path_reflect`, a path-compatible common-basis reflection for
  arbitrary residuals).

Not covered: more than two segments, and tests straddling different requests
on different branches. Generalizing to finite depth means iterating the
basis-leaf step, with request leaves whose second segment again ends in
request leaves.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d}

/-- **Completeness for two test segments around a request.** -/
theorem twoseg_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.RFill C) (F' : T'.RFill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.ReqOK pe F) (hF' : T'.ReqOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillR F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillR F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillR F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillR F')) :=
  TwoSegProofs.twoseg_iff hps T T' F F' hP hP' hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec

/-! # Rank-free completeness across one request

`seg2_iff_spine` and `seg2_iff_ret` compare two independently given
programs. Each is a first segment of fixed pure tests, whose leaves return
or issue one request followed by a later fixed segment of any pure tests,
ending in terminal request spines or returns. Later keys may repeat earlier
keys, including keys that only the other program tested, at any position
in the later segment. No freshness, rank or avoidance condition is assumed.

The proof (`SegSpecProofs`) has four steps.
- **Replay.** Both first segments are replayed natively into their union
  basis, with residuals carried through renaming and contraction.
- **Specialization pass.** The basis tree, the request leaves and the later
  segments are flattened into one control tree, and one whole-tree native
  pruning round is applied (`ControlNormal.round_equiv`). Every request stays
  in place.
  - `spec` reads the result back segment by segment. Every later key equal
    to an earlier basis pin is specialized at its tag. The kept subtree
    reuses the payload by typed contraction, and residuals are renamed
    lawfully.
  - Later keys tested below them are specialized in turn, including repeats
    below fresh later cases.
  - The equality is for the whole program; no open leaf is claimed equal.
- **Avoidance.** Every surviving later key avoids every pin of its path
  (`spec_avoid`, `gav_gspec`), so the second common-basis reflection
  applies at each reachable basis leaf.
- **Reflection.** At such a leaf, request heads are compared and cancelled
  in one compatible admissible choice, and the later segments are compared
  at the child context. A return against a request differs, and empty
  contexts collapse natively.

Not covered: more than one request boundary, and adaptive keys within a
segment.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Rank-free completeness across one request, with terminal spines.** -/
theorem seg2_iff_spine (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (oneKit (spineKit (C := C) pe) pe)) (F' : T'.LFill (oneKit (spineKit (C := C) pe) pe))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) :=
  SegSpecProofs.seg2_iff hps DeepSegProofs.lawful_spine (DeepSegProofs.reflects_spine hps)
    T T' F F' hP hP' hF hF'

/-- **Rank-free completeness across one request, with returns.** -/
theorem seg2_iff_ret (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (oneKit (retKit (C := C) pe) pe)) (F' : T'.LFill (oneKit (retKit (C := C) pe) pe))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFillL _ F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFillL _ F')) :=
  SegSpecProofs.seg2_iff hps RaggedProofs.lawful_ret (RaggedProofs.reflects_ret hps)
    T T' F F' hP hP' hF hF'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

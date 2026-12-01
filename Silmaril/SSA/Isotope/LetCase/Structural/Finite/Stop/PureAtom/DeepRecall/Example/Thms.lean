module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example

/-! # A deeper repeat of a key pinned after the first request

Three test segments around two requests. `progP true` tests `look(x)` only
in its third segment, after `r₂ ← relay(b)`. `progQ` tests it in its second
segment, so the second-segment common basis of the two programs pins
`look(x)` only after the first request. `progP true` is neither a `UsesTop`
nor a ranked-phase program.

- `progP_equal`, `progP_valid`: `progP true` is natively, hence validly,
  equal to `progQ`. The basis case `look(x)` is inserted after
  `find(r₁) = inl b`, and recalled after `r₂ ← relay(b)` on both of its
  branches.
- `completeP`: `progP true` is compared with any ranked-phase program of
  any bound, with a rank-`0` first segment, through `progP_equal` and
  `phase_iff`.
- `deeper_payload_separates`: sending the payload `c` of the later
  `look(x)` is separated from sending `b`. The admissible choice is
  `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
  `look(input 0) = inl (input 9)`, and the replies are `input 7` and
  `input 11`.

The general replay step behind this is `DeepRecallProofs.tree_recall_left`
and `tree_recall_right`. Under a case on a pure key, the entire
continuation control tree, through any number of intervening cases and
request binders, is natively its pruning with the key known.
`seg_recall_left` and `seg_recall_right` read a request followed by a later
test tree back through `SegSpecProofs.spec`. Here, the local recall step is
`recall_left` and `recall_right`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureSum : PureSum (α := Unit) (Φ := DrOp) false := ExampleProofs.pureSum

theorem progQ_ok : segF.LOK (PK 0 3) progQ := ExampleProofs.progQ_ok

theorem progP_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ (progP true)))
      (segF.term (.id _) (segF.toFillL _ progQ)) .unit :=
  ExampleProofs.progP_equal

theorem progP_valid :
    ValidAt false (segF.derivation (.id _) (segF.toFillL _ (progP true)))
      (segF.derivation (.id _) (segF.toFillL _ progQ)) :=
  validAt_of_abortEquiv _ _ (.equiv progP_equal)

theorem completeP {k : Nat} {T' : TestTree DrOp oneAtom oneAtom} (F' : T'.LFill (PK 0 k))
    (hP' : T'.TestsPure false) (hr' : ∀ q ∈ T'.keys, rk q.op ≤ 0) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ (progP true)))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ (progP true)))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  ExampleProofs.completeP F' hP' hr' hF'

theorem deeper_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ (progP true)))
      (segF.derivation (.id _) (segF.toFillL _ (progP false))) :=
  ExampleProofs.deeper_payload_separates

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example

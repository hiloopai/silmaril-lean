module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SumReply.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Opaque.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.SumReplyExample

/-! # Regression: requests with a sum reply

One input `a`; requests `r lo ≤ r hi : () → () + ()` whose reply is a sum of
atoms, and `s lo ≤ s hi : () → ()`. The tree
`case r_l(a) of inl y => (let w = s_m(y) in w) | inr z => z` (`sched l m`,
`Skel.reqS`) runs `r` **once**; its reply tag selects the branch, and only the
left tag triggers the additional visible request `s` on the payload.

- `sched_iff`: `sched l m ⊑ sched l' m'` exactly when `l ≤ l'` and `m ≤ m'`;
  the `←` direction goes through `tree_iff_opaque`;
- **swapped branches are rejected** (`swapped_not`): the tree that returns on
  the left tag and requests on the right;
- **changed branch scheduling is rejected** (`both_not`): the tree that also
  requests `s` on the right tag;
- **an opaque leaf binding the sum reply whole**:
  `sched l m ⊑ let x = r_{l'}(a) in case x of inl y => (let w = s_{m'}(y) in w) | inr z => z`
  exactly when `l ≤ l'` and `m ≤ m'` (`viaX_iff`; the `←` direction goes
  through `tree_term_iff`), and the leaf with exchanged branches is rejected
  (`viaXSwap_not`).

Each rejection uses reply cancellation at a fresh tagged payload (`inl 5` or
`inr 5`): the two sides must agree branch by branch.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **One tag triggers an additional request on the payload, the other returns.** -/
theorem sched_iff (l l' m m' : Lv) :
    Ref ((sched l m).term true) ((sched l' m').term true) N ↔ l ≤ l' ∧ m ≤ m' :=
  sched_iff_proof l l' m m'

/-- **Swapped branches are rejected.** -/
theorem swapped_not (l l' m m' : Lv) :
    ¬ Ref ((sched l m).term true) ((swapped l' m').term true) N :=
  swapped_proof l l' m m'

/-- **Changed branch scheduling is rejected.** -/
theorem both_not (l l' m m' : Lv) : ¬ Ref ((sched l m).term true) ((both l' m').term true) N :=
  both_proof l l' m m'

/-- **A sum reply bound whole inside an opaque leaf.** -/
theorem viaX_iff (l l' m m' : Lv) :
    Ref ((sched l m).term true) (viaX l' m') N ↔ l ≤ l' ∧ m ≤ m' :=
  viaX_iff_proof l l' m m'

/-- **The opaque leaf with exchanged branches is rejected.** -/
theorem viaXSwap_not (l l' m m' : Lv) : ¬ Ref ((sched l m).term true) (viaXSwap l' m') N :=
  viaXSwap_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestSumReplyExample

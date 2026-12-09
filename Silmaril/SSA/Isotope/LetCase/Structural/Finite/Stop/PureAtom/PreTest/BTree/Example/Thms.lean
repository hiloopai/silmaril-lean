module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeExample

/-! # Regression: re-testing a slot after a nested reply

`tree c₁ e₁ e₂ c₂` tests `a`, requests `r : () → (() × ()) + unit`, and re-tests the
same `a` in the pair continuation, after the nested reply has added its two atom
slots. `e₁` and `e₂` contradict the first test; `c₁` and `c₂` are reachable.

- `contra_equiv`: changing the contradictory branch `e₁` from `y` to
  `let w = s(z) in w` (an extra request) gives a **derivably equivalent** term.
  The proof splits both trees on `a` (`BTree.split_equiv`): the re-test is
  pruned through the request body into the pair continuation, and the
  contradictory branch disappears from both sides;
- `reach_not`, `reach_not'`: the **same** change on the reachable branch `c₂` is
  rejected, in both directions. In the models answering `inr` at `a`, exchange
  cancellation at the pair reply compares `c₂` with `y`: one returns at once, the
  other makes a further request.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (Δa rtrg)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **An effect change on a contradictory branch after a nested reply is
irrelevant.** -/
theorem contra_equiv (l m : Lv) : Equiv TEff.pure Γ₀ Δa (base l m).term (contra l m).term N :=
  contra_equiv_proof l m

/-- **The same effect change on a reachable branch is rejected.** -/
theorem reach_not (l l' m m' : Lv) : ¬ Ref (base l m).term (reach l' m').term N :=
  reach_not_proof l l' m m'

/-- **And in the other direction.** -/
theorem reach_not' (l l' m m' : Lv) : ¬ Ref (reach l m).term (base l' m').term N :=
  reach_not'_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeExample

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.OpaqueExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeOpaqueExample

/-! # Regression: a generic request tree against an opaque leaf

Requests `r : () → (() × ()) + unit` and `s : () → ()`, one input `a`. The generic
`BTree` `tT l m` tests `a`, requests `r_l(a)`, and in the pair continuation
re-tests the **same** `a` before requesting `s_m(z)`. The opaque test-free leaf
`leafOf (plain l' m')` is `let c = a in let x = r_{l'}(c) in case x of
inl (y, z) => (let w = s_{m'}(z) in w) | inr _ => c`: the requests are hidden
behind a pure alias, and the whole reply is bound by `x`.

- `tree_leaf_iff` / `leaf_tree_iff`: refinement in **both** directions holds
  exactly when the labels are ordered; the `←` directions go through `btree_iff`
  with a tree on one side and the opaque leaf on the other;
- **a changed operand is rejected** (`operand_not`): the leaf that requests `s`
  on `y` instead of `z`. Cancelling `r` at the pair reply compares the hidden
  operand codes, which differ at the fresh reply slots;
- **a different reachable branch is rejected** (`branch_not`): the leaf whose
  unit branch makes a request.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (Δa rtrg)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

/-- **The generic tree against the opaque leaf.** -/
theorem tree_leaf_iff (l l' m m' : Lv) :
    Ref (tT l m).term (leafOf (plain l' m')).term N ↔ l ≤ l' ∧ m ≤ m' :=
  tree_leaf_iff_proof l l' m m'

/-- **The opaque leaf against the generic tree.** -/
theorem leaf_tree_iff (l l' m m' : Lv) :
    Ref (leafOf (plain l m)).term (tT l' m').term N ↔ l ≤ l' ∧ m ≤ m' :=
  leaf_tree_iff_proof l l' m m'

/-- **A changed operand behind the alias is rejected.** -/
theorem operand_not (l l' m m' : Lv) : ¬ Ref (tT l m).term (leafOf (plainY l' m')).term N :=
  operand_not_proof l l' m m'

/-- **A different reachable branch behind the alias is rejected.** -/
theorem branch_not (l l' m m' : Lv) : ¬ Ref (tT l m).term (leafOf (plainU l' m')).term N :=
  branch_not_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeOpaqueExample

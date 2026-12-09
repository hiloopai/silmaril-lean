module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.NormExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTreeNormExample

/-! # Regression: hand-written mixed terms, compared without supplied trees

Every term below is plain LetCase syntax with its typing derivation. Each is in
the fragment `Frag`, and its `BTree` is computed by `BTree.norm`; the
comparisons go through `frag_iff_norm` (atomic input) and `frag_slot_iff_norm`
(composite input), and the computed normal forms are then compared by
`btree_iff`.

**Atomic input `a`.** `t1 l m` tests the alias `z` of `a`, requests `r_l(z)`,
unpacks the nested pair reply, and re-tests `a` through a second alias `c`
before requesting `s_m(w)`. `u1 l m` is test-free and reads `a` through an
alias.
- `t1_u1_iff` / `u1_t1_iff`: refinement in both directions holds exactly when
  the labels are ordered;
- `t1_u1Y_not`: a changed operand (`s` on `y`) is rejected;
- `t1_u1U_not`: a different reachable branch (a request in the unit branch) is
  rejected;
- `t1_normal`: the normal form of `t1` has test-free leaves and is derivably
  equal to `t1`.

**Composite input `x : (() × ()) + unit`.** `body m eA` unpacks `x` and tests
the component `y`; `uX m'` reads `x` through a pure alias, unpacks it, and
re-tests `y`.
- `body_uX_iff`: refinement holds exactly when the labels are ordered;
- `body_uXY_not`: a changed component (`s` on `y`) is rejected;
- `body_uXU_not`: a changed reachable request (in the unit shape) is rejected.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff Frag)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa body eA)
open PreTestBTreeCtxExample (Γx)
open PreTestBTreeOpaqueExample (tT)

local notation "T" => tTheory (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)

/-- `t1` is in the fragment. -/
theorem t1_in_frag (l m : Lv) : Frag (t1 l m) := t1_frag l m

/-- **The computed normal form of `t1`**: test-free leaves and derivable
equality. -/
theorem t1_normal_form (l m : Lv) :
    (PreTest.BTree.norm (dt1 l m) σa).TLeaves ∧
      AbortEquiv TEff.pure Γ₀ Δa (t1 l m) (tT l m).term N :=
  t1_normal l m

theorem t1_u1_iff (l l' m m' : Lv) : Ref Δa (t1 l m) (u1 l' m') N ↔ l ≤ l' ∧ m ≤ m' :=
  t1_u1_iff_proof l l' m m'

theorem u1_t1_iff (l l' m m' : Lv) : Ref Δa (u1 l m) (t1 l' m') N ↔ l ≤ l' ∧ m ≤ m' :=
  u1_t1_iff_proof l l' m m'

theorem t1_u1Y_not (l l' m m' : Lv) : ¬ Ref Δa (t1 l m) (u1Y l' m') N :=
  t1_u1Y_not_proof l l' m m'

theorem t1_u1U_not (l l' m m' : Lv) : ¬ Ref Δa (t1 l m) (u1U l' m') N :=
  t1_u1U_not_proof l l' m m'

theorem body_uX_iff (m m' : Lv) : Ref Γx (body m eA) (uX m') N ↔ m ≤ m' :=
  body_uX_iff_proof m m'

theorem body_uXY_not (m m' : Lv) : ¬ Ref Γx (body m eA) (uXY m') N :=
  body_uXY_not_proof m m'

theorem body_uXU_not (m m' : Lv) : ¬ Ref Γx (body m eA) (uXU m') N :=
  body_uXU_not_proof m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestBTreeNormExample

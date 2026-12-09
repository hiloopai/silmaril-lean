module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeNormExample

/-! # Regression: computed generator keys before and after a nested reply

The hand-written term `t l m` binds `z = g(a)`, tests `z` before the request
`r_l(a)` with nested reply `(() × ()) + unit`, and after the pair reply
`(y, w)` tests `g(y)` on the reply's first component. No tree is supplied:
`KTree.knorm` computes the keyed trees under the identity assignment.

- `knorm_t`: the computed tree is `tOne l m` of `PreTestKTreeReqExample`: the
  let-bound `z` is read as the **symbolic key** `g(a)` before the request, and
  the test of `g(y)` is keyed by `g` applied to the reply's slot `y`;
- `knorm_tA`: with the second test changed to `test(g(a))`, the computed tree
  is `tSwap l m` (the key `g(a)` over the reply's slots);
- `t_normal`: the computed tree has test-free leaves and is derivably `t`;
- **`t_iff`**: refinement between two instances holds exactly when the labels
  are ordered (through `kterm_iff_norm` and `one_iff`);
- **`t_tA_not`**: **changing the second test to `g(a)` is rejected**
  (through `kterm_iff_norm` and `one_swap_not`: at the canonical fresh reply,
  `g(y)` and `g(a)` have different codes).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open PreTest (KTree tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa)
open PreTestKTreeReqExample (tOne tSwap)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem knorm_t (l m : Lv) : (KTree.knorm (dt l m) σa).term = (tOne l m).term := knorm_t_proof l m

theorem knorm_tA (l m : Lv) : (KTree.knorm (dtA l m) σa).term = (tSwap l m).term :=
  knorm_tA_proof l m

theorem t_normal (l m : Lv) :
    (KTree.knorm (dt l m) σa).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Δa (t l m) (tOne l m).term N :=
  t_normal_proof l m

theorem t_iff (l l' m m' : Lv) : Ref (t l m) (t l' m') N ↔ l ≤ l' ∧ m ≤ m' := t_iff_proof l l' m m'

theorem t_tA_not (l l' m m' : Lv) : ¬ Ref (t l m) (tA l' m') N := t_tA_not_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample

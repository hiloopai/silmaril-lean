module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.CtxExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Ctx.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeCtxExample

/-! # Regression: two composite inputs, a pair and a sum

The input context `Γ2` is `p : () × (), x : () + unit`. No plan and no tree is
supplied: the plan exists by `KPlan.synth`, and `KTree.knorm` computes the keyed
trees at the canonical leaves `cInl` (`p = (a, b)`, `x = inl y`) and `cInr`
(`p = (a, b)`, `x = inr ()`).

- `knorm_t_inl`: at `cInl`, the computed tree of `t` tests the **symbolic key
  `g(b)` on the pair's exposed component**, requests `r_l(y)` on the sum's
  payload, and after the pair reply `(y₁, w)` tests the key `g(y₁)` (`TInl`);
  `knorm_t2_inl` and `knorm_tW_inl`: the other two terms compute the same tree
  there;
- `knorm_t_inr` / `knorm_tW_inr`: at `cInr`, `t` returns `a`, `tW` returns `b`;
- **`t_t2`**: `t` and the differently scheduled `t2` (case on `x` first, unpack
  `p` in each branch) refine each other (`kctx_iff_leaves`); `t_t2_valid`: hence
  ordered strong Elgot validity of the original typed terms (`kctx_iff_valid`);
- **`t_tW_not`**: **the wrong composite branch is rejected**: `tW` returns the
  other component `b` in `x`'s `inr` branch; the leaf `cInr` separates them at
  the canonical codes.

No equations between generators are assumed or used.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreTest (KTree CShape tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T)

theorem knorm_t_inl (l m : Lv) :
    (KTree.knorm (dt l m) (CShape.assign cInl)).term = (TInl l m).term := knorm_t_inl_proof l m

theorem knorm_t2_inl (l m : Lv) :
    (KTree.knorm (dt2 l m) (CShape.assign cInl)).term = (TInl l m).term := knorm_t2_inl_proof l m

theorem knorm_tW_inl (l m : Lv) :
    (KTree.knorm (dtW l m) (CShape.assign cInl)).term = (TInl l m).term := knorm_tW_inl_proof l m

theorem knorm_t_inr (l m : Lv) :
    (KTree.knorm (dt l m) (CShape.assign cInr)).term = (ret (Γ := Δ2) 0 rfl).term :=
  knorm_t_inr_proof l m

theorem knorm_tW_inr (l m : Lv) :
    (KTree.knorm (dtW l m) (CShape.assign cInr)).term = (ret (Γ := Δ2) 1 rfl).term :=
  knorm_tW_inr_proof l m

theorem t_t2 (l m : Lv) : Ref Γ2 (t l m) (t2 l m) N ∧ Ref Γ2 (t2 l m) (t l m) N := t_t2_proof l m

theorem t_t2_valid (l m : Lv) :
    OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dt l m)) (Morphism.CaseIter.derivation (dt2 l m)) :=
  (PreTest.kctx_iff_valid (dt l m) (dt2 l m)).mp (t_t2 l m).1

theorem t_tW_not (l m l' m' : Lv) : ¬ Ref Γ2 (t l m) (tW l' m') N := t_tW_not_proof l m l' m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeCtxExample

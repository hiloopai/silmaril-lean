module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.OperandExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeOperandExample

/-! # Regression: effectful operands

Hand-written source terms with **effectful operands**; no tree is supplied:
`KTree.knorm` computes the keyed trees (`rfl`) under the identity assignment.

- **`knorm_t`**: `case test(g(s_m(a))) of inl _ => case r_l(a) of … | inr _ => a`
  computes the exact sequence: the request `s_m(a)`, then the test keyed by
  the **generator applied to its reply** `g(x)`, then (on `inl`) the request
  `r_l(a)` with reply `(() × ()) + unit`, whose pair continuation tests the key
  `g(y)` on the reply's first component (`TT`);
- **`t_u`**: the explicit let-bound form `let x = s_m(a) in let k = g(x) in
  case test(k) of …` computes the same tree, and the two refine each other;
  `t_u_valid`: hence ordered strong Elgot validity of the original terms;
- **`t_tE_not`**: an observable request **before** the first one
  (`let _ = s_m(a) in t`) is rejected, with any labels;
- **`t_tS_not`**: **swapping the operand's nesting** (`test(s_m(g(a)))`, a
  request on the generator result rather than a generator on the reply) is
  rejected, with any labels: the first calls name different codes, and a
  generator code is never an input code (no equations between generators);
- `knorm_tP` / `tP_uP`: a pair of requests `(s_m(a), s_m'(a))` is sequenced left
  to right (`TPair`), as its explicit let-bound form.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreTest (KTree tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa)
open PreTestKTreeNormExample (σa)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem knorm_t (l m : Lv) : (KTree.knorm (dt l m) σa).term = (TT l m).term := knorm_t_proof l m

theorem knorm_u (l m : Lv) : (KTree.knorm (du l m) σa).term = (TT l m).term := knorm_u_proof l m

theorem knorm_tE (l m : Lv) : (KTree.knorm (dtE l m) σa).term = (TE l m).term := knorm_tE_proof l m

theorem knorm_tS (l m : Lv) : (KTree.knorm (dtS l m) σa).term = (TS l m).term := knorm_tS_proof l m

theorem knorm_tP (m m' : Lv) : (KTree.knorm (dtP m m') σa).term = (TPair m m').term :=
  knorm_tP_proof m m'

theorem t_u (l m : Lv) : Ref (t l m) (u l m) N ∧ Ref (u l m) (t l m) N := t_u_proof l m

theorem t_u_valid (l m : Lv) :
    OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dt l m)) (Morphism.CaseIter.derivation (du l m)) :=
  (PreTest.kterm_iff_valid PreTestBTreeNormExample.Δa_atom (dt l m) (du l m)).mp (t_u l m).1

theorem t_tE_not (l m l' m' : Lv) : ¬ Ref (t l m) (tE l' m') N := t_tE_not_proof l m l' m'

theorem t_tS_not (l m l' m' : Lv) : ¬ Ref (t l m) (tS l' m') N := t_tS_not_proof l m l' m'

theorem tP_uP (m m' : Lv) : Ref (tP m m') (uP m m') N ∧ Ref (uP m m') (tP m m') N :=
  tP_uP_proof m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeOperandExample

module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Norm.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Thms

/-! # Proofs: computed generator keys before and after a nested reply

The keyed trees are computed (`rfl`) from the hand-written terms; the
comparisons are those of `PreTestKTreeReqExample` on the computed trees.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open PreTest
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa)
open PreTestKTreeReqExample (tOne tSwap one_iff one_swap_not)
open PreTestBTreeNormExample (Δa_atom)

set_option backward.isDefEq.respectTransparency false

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa



/-- The computed tree of `t`: the key `g(a)` before the request, `g(y)` after. -/
theorem knorm_t_proof (l m : Lv) : (KTree.knorm (dt l m) σa).term = (tOne l m).term := rfl

/-- The computed tree of `tA`: the key `g(a)` before the request and after. -/
theorem knorm_tA_proof (l m : Lv) : (KTree.knorm (dtA l m) σa).term = (tSwap l m).term := rfl

theorem t_normal_proof (l m : Lv) :
    (KTree.knorm (dt l m) σa).TLeaves ∧ AbortEquiv TEff.pure Γ₀ Δa (t l m) (tOne l m).term N := by
  have h := KTree.knorm_spec Δa_atom (dt l m)
  rw [knorm_t_proof] at h
  exact h

theorem t_iff_proof (l l' m m' : Lv) : Ref (t l m) (t l' m') N ↔ l ≤ l' ∧ m ≤ m' := by
  rw [kterm_iff_norm Δa_atom (dt l m) (dt l' m'), knorm_t_proof, knorm_t_proof]
  exact one_iff l l' m m'

theorem t_tA_not_proof (l l' m m' : Lv) : ¬ Ref (t l m) (tA l' m') N := by
  rw [kterm_iff_norm Δa_atom (dt l m) (dtA l' m'), knorm_t_proof, knorm_tA_proof]
  exact one_swap_not l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample

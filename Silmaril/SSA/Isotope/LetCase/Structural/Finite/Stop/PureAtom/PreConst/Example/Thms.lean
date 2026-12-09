module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConst.Example

/-! # Regression: typed constants feeding an ordered primitive

Constants `zero one : unit → ()` and primitives `lo ≤ hi : () → unit`, in the
empty context:
- **constants are pure values**: `zero()` runs to `pure` of its own code. It is
  never a pending request (`lit_run`);
- **constants are not conflated**: neither `zero() ⊑ one()` nor
  `one() ⊑ zero()` is derivable or valid;
- **a constant feeding the preorder**: `lo(c()) ⊑ hi(c())` is derivable and
  valid in the ordered strong Elgot class, and `hi(c()) ⊑ lo(c())` is neither;
- **operands stay distinct under the preorder**: `lo(zero()) ⊑ hi(one())` is
  not derivable, although `lo ≤ hi`. In general `l(c()) ⊑ l'(c'())` holds
  exactly when `l ≤ l'` and `c = c'` (`call_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open PreConst (constTheory ocrun)

local notation "T" => constTheory (C := Lit) (cty := fun _ => ()) (K := Unit) (P := fun _ => Lv)
  (src := fun _ => Ty.base ()) (trg := fun _ => Ty.unit)
local notation "Ref" => Refinement false Γ₀ (Ordered.caseTheory T)
  (BoundCtx.nil : BoundCtx (Ty Unit) 0)

/-- A constant runs to `pure` of its own code. -/
theorem lit_run (c : Lit) (ρ : BoundEnv (CVal Unit Sig) (.nil : BoundCtx (Ty Unit) 0)) :
    ocrun (dLit c) ρ = pure (Code.app (.const c) Code.unit) := by
  rw [show ρ = ρ₀ from funext fun i => i.elim0]
  exact lit_run_proof c

theorem lit_distinct : ¬ Ref (lit .zero) (lit .one) (Ty.base ()) :=
  lit_distinct_proof

theorem lit_distinct_valid :
    ¬ OrderedLocallySmallValidity false (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dLit .zero)) (Morphism.CaseIter.derivation (dLit .one)) :=
  fun h => lit_distinct ((PreConst.refinement_iff_valid (dLit .zero) (dLit .one)).2 h)

/-- `l(c()) ⊑ l'(c'())` exactly when `l ≤ l'` and `c = c'`. -/
theorem call_iff (l l' : Lv) (c c' : Lit) :
    Ref (call l c) (call l' c') Ty.unit ↔ l ≤ l' ∧ c = c' := by
  constructor
  · exact fun h => call_tag h
  · rintro ⟨hl, rfl⟩
    exact .primitive (Or.inl ⟨(), l, l', lit c, hl, rfl, rfl⟩) (dCall l c).toHasType
      (dCall l' c).toHasType

theorem call_mono (c : Lit) : Ref (call .lo c) (call .hi c) Ty.unit :=
  (call_iff _ _ _ _).2 ⟨show Lv.leb .lo .hi = true from rfl, rfl⟩

theorem call_valid (c : Lit) :
    OrderedLocallySmallValidity false (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dCall .lo c)) (Morphism.CaseIter.derivation (dCall .hi c)) :=
  (PreConst.refinement_iff_valid (dCall .lo c) (dCall .hi c)).1 (call_mono c)

theorem call_not_back (c : Lit) : ¬ Ref (call .hi c) (call .lo c) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _).1 h).1 (show ¬ Lv.leb .hi .lo = true by decide)

theorem call_lit_distinct : ¬ Ref (call .lo .zero) (call .hi .one) Ty.unit :=
  fun h => absurd ((call_iff _ _ _ _).1 h).2 (show Lit.zero ≠ Lit.one by decide)

theorem call_lit_distinct_valid :
    ¬ OrderedLocallySmallValidity false (Ordered.embedTheory T)
      (Morphism.CaseIter.derivation (dCall .lo .zero))
      (Morphism.CaseIter.derivation (dCall .hi .one)) :=
  fun h => call_lit_distinct
    ((PreConst.refinement_iff_valid (dCall .lo .zero) (dCall .hi .one)).2 h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreConstExample

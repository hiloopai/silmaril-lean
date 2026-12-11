module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.HOL.Shallow.Examples

open Institution.Metatheory (HolSig)
open scoped Silmaril.Logic.Isabelle.HOL.Shallow

universe u
variable (S : HolSig)

/-- Quote `⋀x :: bool. Trueprop x ⟹ Trueprop (x = True)`. -/
noncomputable def eqTrue :=
  let wf : HOLLight.Ty.bool.WellFormed S.sig.tyOps := trivial
  let x := HOLLight.Shallow.Quote.bvar.{u} (sig := S.sig) (Γ := [.bool]) 0 rfl wf
  let eq := HOLLight.Shallow.Quote.eqConst (sig := S.sig) (Γ := [.bool]) wf
  isa_all% wf (isa_prop% x ⟹ᵢ isa_prop% (isa_app% eq [x, HOLLight.Shallow.Quote.truth]))

theorem eqTrue_valid (M : HOLLight.Model.{u} S.sig) :
    Pure.Valid (expand M) (eqTrue.{u} S).sentence :=
  ((eqTrue S).valid_iff M).mpr fun _ _ _ x hx =>
    (HOLLight.Carrier.truth_eq x _).mpr ((HOLLight.Carrier.eq_truth_iff x).mpr hx)

end Silmaril.Logic.Isabelle.HOL.Shallow.Examples

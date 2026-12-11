module

public import Silmaril.Logic.Lem.Directives.Cmm.Whole.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Whole.Proofs
open Core

theorem unique {D : TypeModel} (h : Sugar.Sets.Realizes D) (δ : TyEnv 1) (o : Op)
    (x y : Val δ o.type) (hx : Law h δ o x) (hy : Law h δ o y) : x = y := by
  cases o with
  | countable => exact funext fun s => Bool.eq_iff_iff.mpr ((hx s).trans (hy s).symm)
  | minimal =>
    funext s r
    apply (members h δ elt).injective
    exact funext fun a => Bool.eq_iff_iff.mpr ((hx s r a).trans (hy s r a).symm)

end Silmaril.Logic.Lem.Directives.Cmm.Whole.Proofs

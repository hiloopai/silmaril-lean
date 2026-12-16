module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPool.Thms
import Silmaril.Proofs.SSA.HavocAllocation.Probe

/-!
# The precise limit of opening the fresh name in §4.8

New separation result for Neel Krishnaswami's concurrent SSA.
The negative result concerns the premise of `CDer.congNew`.
It cannot decide the equation between regions that bind the address.
-/

public section

namespace SSA.HavocAllocation

open Ref SSA.Std Nom SepAlg HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig}
  {Q : Assn (model A) Γ} {w : Tm sig .pure Γ (.base .val)}
  {γ : (model A).env Γ} {l y : A} {D : Finset A} {h : Heap A}

local notation "M" => Model.Mt (model A)
local notation "Loc" => Ty.base SBase.loc

local instance : SepAlg (Tok A (thr A).Fml) :=
  (inferInstance : NomSepAlg A (Tok A (thr A).Fml)).toSepAlg

/-- If the observer knows the prospective address, a frame claiming
it and any original key distinguishes both placements from allocation
first. The address may be fresh for the entire input. -/
theorem not_showsLe (hd : ((Q.wk (A := .unit)).fam γ).Determinate)
    (hh : h ∈ Q.sat γ) (hy : y ∈ h.dom) (he : supp γ ⊆ D) (hl : l ∈ D) (hu : supp h ⊆ D)
    (p : Placement) (hne : p ≠ .after) :
    ¬ Pool.ShowsLe M (thr A).sem D ((body p Q w (response Loc)).den (γ, l))
      ((body .after Q w (response Loc)).den (γ, l)) (h, emp) :=
  Proofs.not_showsLe hd hh hy he hl hu p hne

/-- The fresh-variable guard used by the congruence rule cannot
prevent this observation on a nonempty heap. -/
theorem pool_requires_emp (p : Placement) (hne : p ≠ .after)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (e : PoolEqAt (body p Q w (response Loc)) (body .after Q w (response Loc))
      ((liftA (thr A) Q).wk.and Assn.fresh)) : Q.Entails .emp :=
  Proofs.pool_requires_emp p hne hd e

/-- For either flag, this application of congruence under `new`
can prove the response equation exactly when Q entails emp. -/
theorem open_iff (b : Bool) (p : Placement) (hne : p ≠ .after)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    CDer (specs A) (eff A) (ax A) (.eqReg b (resultType Q SEOp.alloc w .unit).wk
      (body p Q w (response Loc)) (body .after Q w (response Loc)) ((liftA (thr A) Q).wk.and Assn.fresh))
      ↔ Q.Entails .emp :=
  Proofs.open_iff b p hne hd

end SSA.HavocAllocation

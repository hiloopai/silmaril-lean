module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
import Silmaril.Proofs.SSA.HavocAllocation.Models

/-! # Why pointwise models of the outer laws cannot separate the placements -/

public section

namespace SSA.HavocAllocation

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {k : sig.LTy}

local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "post" => Spec.postAt (Specs.sp (specs A) SEOp.alloc)

variable {Q : Assn (model A) Γ} {F : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr A) (.base .loc :: Γ) k .reg} {ε : Fx}
  (E : EqSem (thr A)) (sat : E.Sat (effSem A) (eff A) (ax A) true)

include sat

/-- At the standard heap, **every** equality interpretation satisfying
the original outer laws validates both placements with a split typing.
No preservation of effects by E or bound on Q is required. -/
theorem all_outer (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε)) :
    CEqReg E L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
      ((liftA T Q).star F) :=
  Proofs.all_outer E sat p hd h

/-- The same is true of the normalization under a private name.
Hence no such interpretation is a countermodel to the outer test. -/
theorem all_outer_new (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε)) :
    CEqReg E L (.new (body p Q w r)) (.new (body .after Q w r)) ((liftA T Q).star F) :=
  Proofs.all_outer_new E sat p hd h

end SSA.HavocAllocation

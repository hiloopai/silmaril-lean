module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.HavocDerivations.Boundary.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

/-! # Why pointwise models of the outer laws cannot separate the placements -/

public section

namespace SSA.HavocAllocation.Proofs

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

private theorem holds {s t : CTm T Γ k .reg} (e : D (.eqReg true L s t F)) :
    CEqReg E L s t F := by
  have laws : ∀ b, ((teqEq A).pick E b).Sat (effSem A) (eff A) (ax A) b := by
    intro b
    cases b
    · exact sat_teqEq_inner
    · exact sat
  exact CDer.sound equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGens.std equivariant noInvent Heap.w1 localAct specs_valid (eff A))
    ((teqEq A).pick E) laws keepsEff_teqEq e

theorem all_outer (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε)) :
    CEqReg E L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
      ((liftA T Q).star F) := by
  intro γ q hq
  obtain ⟨n, hn⟩ := (covers_input γ q).mp hq
  exact holds E sat (alloc_cover p n hd h) γ q hn

theorem all_outer_new (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε)) :
    CEqReg E L (.new (body p Q w r)) (.new (body .after Q w r)) ((liftA T Q).star F) :=
  (holds E sat (expand hd h p)).symm.trans
    ((all_outer E sat p hd h).trans (holds E sat (expand hd h .after)))

end SSA.HavocAllocation.Proofs

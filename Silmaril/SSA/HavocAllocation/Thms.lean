module

public import Silmaril.SSA.HavocAllocation.Defs
import Silmaril.Proofs.SSA.HavocAllocation.Binder

/-!
# A uniform syntactic test of allocation exchange and absorption

New derivations in Neel Krishnaswami's standard concurrent calculus,
§4.8 and L1. Use `before` for exchange and `both` for absorption.
The two terms in the test each bind the name, even at the outer flag.
-/

public section

namespace SSA.HavocAllocation

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {k : sig.LTy}

local notation "T" => thr A
local notation "D" => CDer (specs A) (eff A) (ax A)
local notation "Loc" => Ty.base SBase.loc
local notation "post" => Spec.postAt (Specs.sp (specs A) SEOp.alloc)

variable {Q : Assn (model A) Γ} {F : CAssn (thr A) Γ} {L : LTyR (thr A).parts Γ k}
  {w : Tm sig .pure Γ (.base .val)}
  {r : CTm (thr A) (.base .loc :: Γ) k .reg} {ε : Fx} {b : Bool}

/-- Pure fresh-name generation commutes with any precise reset. -/
theorem havoc_new (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r ((liftA T Q.wk).star F.wk) ε)) :
    D (.eqReg b L (CTm.havoc Q (.new r)) (.new (CTm.havoc Q.wk r)) ((liftA T Q).star F)) :=
  Proofs.havoc_new hd h

/-- The test returns the allocated address with both heap parts. -/
theorem response_typed :
    D (.reg .part (resultType Q SEOp.alloc w .unit).wk (response Loc)
      (input Q.wk (post w .unit) (.emp : CAssn T Γ).wk) Fx.none) :=
  Proofs.response_typed

variable (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
  (h : CDer (specs A) (eff A) (ax A)
    (.reg .part L.wk r (input Q.wk (((specs A).sp SEOp.alloc).postAt w .unit) F.wk) ε))

include hd h

/-- The opened body remains partially typed even at an arbitrary address. -/
theorem body_typed (p : Placement) :
    D (.reg .part L.wk (body p Q w r) ((liftA T Q.wk).star F.wk) Fx.none) :=
  Proofs.body_typed hd h p

/-- Hoist the name binder and replace allocation by a cell inhale. -/
theorem expand (p : Placement) :
    D (.eqReg b L (p.region Q SEOp.alloc w r) (.new (body p Q w r)) ((liftA T Q).star F)) :=
  Proofs.expand hd h p

/-- For any split and typed continuation, compare the bodies under `new`. -/
theorem placements_iff (p : Placement) :
    D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
      ((liftA T Q).star F)) ↔
    D (.eqReg b L (.new (body p Q w r)) (.new (body .after Q w r)) ((liftA T Q).star F)) :=
  Proofs.placements_iff hd h p

/-- If the reset owns nothing, the bodies agree even with the address exposed. -/
theorem empty_body (p : Placement) (empty : Q.Entails .emp) :
    D (.eqReg b L.wk (body p Q w r) (body .after Q w r) ((liftA T Q.wk).star F.wk)) :=
  Proofs.empty_body hd h p empty

omit h in
/-- One equation under `new` is necessary and sufficient for the original
placement at every remainder and typed suffix. No size bound is needed. -/
theorem response_test_iff (p : Placement) :
    D (.eqReg b (resultType Q SEOp.alloc w .unit) (.new (body p Q w (response Loc)))
      (.new (body .after Q w (response Loc))) (liftA T Q)) ↔
    ∀ (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr A).parts Γ k)
      (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T Q).star F)) :=
  Proofs.response_test_iff hd p

omit h in
/-- Both laws for **all** split suffixes at this flag reduce to moving
one exhale past allocation with a fixed refill and return. No formula
for Q, finiteness bound or equation under an exposed address is needed. -/
theorem removal_test_iff :
    D (.eqReg b (resultType Q SEOp.alloc w .unit)
      (.exhale .unit Q.wk (CTm.op SEOp.alloc w (supply Q.wk (response Loc))).wk)
      (.op SEOp.alloc w (.exhale .unit Q.wk.wk (supply Q.wk (response Loc)).wk))
      (liftA T Q)) ↔
    ∀ (p : Placement) (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr A).parts Γ k)
      (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk (post w .unit) F.wk) ε) →
      D (.eqReg b L (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T Q).star F)) :=
  Proofs.removal_test_iff hd

end SSA.HavocAllocation

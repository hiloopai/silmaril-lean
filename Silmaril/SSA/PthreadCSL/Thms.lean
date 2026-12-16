module

public import Silmaril.SSA.PthreadCSL.Defs
import Silmaril.Proofs.SSA.PthreadCSL.Thms

/-! # Critical sections and recovery of the last mutex permission at join -/

public section

namespace Silmaril.SSA.PthreadCSL

open _root_.SSA _root_.SSA.Ref SeparationInstitution.Concurrent
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {x y z : Share} {v : Tm S .pure Γ (.base T.lck)} {R Q : FmlIn T Γ}
  {m : WithTop ℕ} {O : Finset ℕ} {F G : CAssn T Γ} {r : CTm T Γ l .reg}

theorem split (h : z.amount = x.amount + y.amount) :
    permit z v R = (permit x v R).star (permit y v R) :=
  Proofs.split h

/-- Aliased cells must agree on the formula and fit in one whole
permission. At most one share can have the held bit. -/
theorem compatible {v' : Tm S .pure Γ (.base T.lck)} {γ : I.env Γ} {a b : Bool}
    {p : LPart 𝔸 W T.Fml} (same : T.lckN.nm (I.val v γ) = T.lckN.nm (I.val v' γ))
    (h : p ∈ ((cellA x.amount x.pos x.bound a v R).star
      (cellA y.amount y.pos y.bound b v' Q)).sat γ) :
    R.at γ = Q.at γ ∧ x.amount + y.amount ≤ 1 ∧ ¬ (a = true ∧ b = true) :=
  Proofs.compatible same h

/-- A destroy permission excludes even a differently named alias. -/
theorem destroy_exclusive {v' : Tm S .pure Γ (.base T.lck)} {γ : I.env Γ} {b : Bool}
    (same : T.lckN.nm (I.val v γ) = T.lckN.nm (I.val v' γ)) :
    ((permit whole v R).star (cellA y.amount y.pos y.bound b v' Q)).sat γ = ∅ :=
  Proofs.destroy_exclusive same

theorem guard_wk {A : S.Ty} (a : Var Γ (.base T.lck)) :
    (guard x (.var a) R m O F).wk (A := A) = guard x (.var (.s a)) R.wk m O F.wk :=
  Proofs.guard_wk a

variable (hw : NomSepAlg.W1 𝔸 W)
include hw

/-- Partial correctness permits waiting without an order proof. -/
theorem enter {μ : Mode} (order : μ = .tot → Below R.lv m O)
    (next : Region μ L r (inside x v R m O F)) :
    Region μ L (.acquire v r) (outside x v R m O F) :=
  Proofs.enter hw order next

/-- Erasing the acquired level restores O provided it was absent on entry. -/
theorem leave {μ : Mode} (fresh : R.lv ∉ O)
    (movable : μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (next : Region μ L r (outside x v R m O F)) :
    Region μ L (.release v r) (inside x v R m O F) :=
  Proofs.leave hw fresh movable next

/-- A continuation transformer may change private resources but must restore the payload. -/
theorem critical (body : CTm T Γ l .reg → CTm T Γ l .reg)
    (order : Below R.lv m O) (movable : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (step : ∀ k, Region .tot L k (inside x v R m O G) →
      Region .tot L (body k) (inside x v R m O F))
    (next : Region .tot L r (outside x v R m O G)) :
    Region .tot L (.acquire v (body (.release v r))) (outside x v R m O F) :=
  Proofs.critical hw body order movable step next

/-- Recover the child's complementary permission, then consume the whole
permission. The continuation owns the protected payload and the private frame. -/
theorem joinDestroy {a : Tm S .pure Γ (.base T.tid)}
    (order : Below Q.lv m O) (returns : Q.assn = permit y v R)
    (sum : whole.amount = x.amount + y.amount)
    (next : Region .tot L r (R.assn.star ((obsA T Γ m O).star F))) :
    Region .tot L (.join a (.destroy v r)) (outside x v R m O ((handle a Q).star F)) :=
  Proofs.joinDestroy hw order returns sum next

end Silmaril.SSA.PthreadCSL

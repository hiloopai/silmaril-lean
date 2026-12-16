module

public import Silmaril.SSA.PthreadCSL.Defs

/-! # Critical sections and recovery of the last mutex permission at join -/

public section

namespace Silmaril.SSA.PthreadCSL.Proofs

open _root_.SSA _root_.SSA.Ref SeparationInstitution.Concurrent
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {x y z : Share} {v : Tm S .pure Γ (.base T.lck)} {R Q : FmlIn T Γ}
  {m : WithTop ℕ} {O : Finset ℕ} {F G : CAssn T Γ} {r : CTm T Γ l .reg}

theorem split (h : z.amount = x.amount + y.amount) :
    permit z v R = (permit x v R).star (permit y v R) := by
  exact Std.cellA_split x.pos y.pos z.bound h v R

/-- Aliased cells must agree on the formula and fit in one whole
permission. At most one share can have the held bit. -/
theorem compatible {v' : Tm S .pure Γ (.base T.lck)} {γ : I.env Γ} {a b : Bool}
    {p : LPart 𝔸 W T.Fml} (same : T.lckN.nm (I.val v γ) = T.lckN.nm (I.val v' γ))
    (h : p ∈ ((cellA x.amount x.pos x.bound a v R).star
      (cellA y.amount y.pos y.bound b v' Q)).sat γ) :
    R.at γ = Q.at γ ∧ x.amount + y.amount ≤ 1 ∧ ¬ (a = true ∧ b = true) := by
  obtain ⟨l, r, hl, hr, join⟩ := h
  have edge := join.1.2.2.1 (T.lckN.nm (I.val v γ))
  rw [hl.1, hr.1] at edge
  unfold cellAt at edge
  rw [← same] at edge
  change OJoin ((FMap.single _ _).val _) ((FMap.single _ _).val _) _ at edge
  rw [FMap.val_single_self, FMap.val_single_self] at edge
  obtain ⟨c, eq, _⟩ := OJoin.some_some_iff.mp edge
  exact ⟨eq.1, eq.2.2.1 ▸ c.le, eq.2.2.2.1⟩

/-- A destroy permission excludes even a differently named alias. -/
theorem destroy_exclusive {v' : Tm S .pure Γ (.base T.lck)} {γ : I.env Γ} {b : Bool}
    (same : T.lckN.nm (I.val v γ) = T.lckN.nm (I.val v' γ)) :
    ((permit whole v R).star (cellA y.amount y.pos y.bound b v' Q)).sat γ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p h
  have bound := (compatible (x := whole) (y := y) same h).2.1
  exact (not_le_of_gt (lt_add_of_pos_right 1 y.pos)) bound

theorem guard_wk {A : S.Ty} (a : Var Γ (.base T.lck)) :
    (guard x (.var a) R m O F).wk (A := A) = guard x (.var (.s a)) R.wk m O F.wk := by
  unfold guard
  rw [Std.wk_star, Std.wk_star, Std.obsA_wk, Std.cellA_wk]
  rfl

variable (hw : NomSepAlg.W1 𝔸 W)
include hw

/-- Partial correctness permits waiting without an order proof. -/
theorem enter {μ : Mode} (order : μ = .tot → Below R.lv m O)
    (next : Region μ L r (inside x v R m O F)) :
    Region μ L (.acquire v r) (outside x v R m O F) := by
  unfold inside guard at next
  rw [← Std.star_acq] at next
  cases μ
  · exact acquire_part hw next
  · exact acquire_tot hw (order rfl) next

/-- Erasing the acquired level restores O provided it was absent on entry. -/
theorem leave {μ : Mode} (fresh : R.lv ∉ O)
    (movable : μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (next : Region μ L r (outside x v R m O F)) :
    Region μ L (.release v r) (inside x v R m O F) := by
  unfold inside guard
  rw [← Std.star_acq]
  unfold outside permit at next
  rw [← Finset.erase_insert fresh] at next
  cases μ
  · exact release_part hw next
  · exact release_tot hw (movable rfl) next

/-- A continuation transformer may change private resources but must restore the payload. -/
theorem critical (body : CTm T Γ l .reg → CTm T Γ l .reg)
    (order : Below R.lv m O) (movable : ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p)
    (step : ∀ k, Region .tot L k (inside x v R m O G) →
      Region .tot L (body k) (inside x v R m O F))
    (next : Region .tot L r (outside x v R m O G)) :
    Region .tot L (.acquire v (body (.release v r))) (outside x v R m O F) := by
  have fresh : R.lv ∉ O := fun h => Nat.lt_irrefl _ (order.2 _ h)
  exact enter hw (fun _ => order) (step _ (leave hw fresh (fun _ => movable) next))

/-- Recover the child's complementary permission, then consume the whole
permission. The continuation owns the protected payload and the private frame. -/
theorem joinDestroy {a : Tm S .pure Γ (.base T.tid)}
    (order : Below Q.lv m O) (returns : Q.assn = permit y v R)
    (sum : whole.amount = x.amount + y.amount)
    (next : Region .tot L r (R.assn.star ((obsA T Γ m O).star F))) :
    Region .tot L (.join a (.destroy v r)) (outside x v R m O ((handle a Q).star F)) := by
  have hd : Region .tot L (.destroy v r) ((permit whole v R).star ((obsA T Γ m O).star F)) :=
    destroy hw next
  rw [split sum] at hd
  have h : Region .tot L (.destroy v r)
      (((obsA T Γ m O).star Q.assn).star ((permit x v R).star F)) := by
    rw [returns]
    convert hd using 1; ac_rfl
  unfold outside
  convert join_tot (v := a) hw order h using 1; ac_rfl

end Silmaril.SSA.PthreadCSL.Proofs

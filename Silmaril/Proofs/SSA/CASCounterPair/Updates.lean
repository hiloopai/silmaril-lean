module

public import Silmaril.Proofs.SSA.CASCounterPair.Turns

/-! Updating the scheduled contender, then dropping the joined child. -/

public section
namespace SSA.CASCounterPair.Proofs

open RAV
variable {A : Type} [DecidableEq A] (l a : A) (V : RA.View A) (t : ℕ)
    {p q : Phase} {i : Side} {k : ℕ}

private theorem update_child (u v w : Code A) :
    ((St.init u).addThr a v).setTree (.inl a) w = (St.init u).addThr a w := by
  have he : ((St.init u).addThr a v).thr.val a = some (Tree.fs A v, ThrMode.joinable) :=
    FMap.val_insert_self ..
  rw [St.setTree_inl_some he]
  simp only [St.addThr, St.thr_mk, St.main_mk, St.lk_mk, FMap.insert_insert]

theorem update_pool (tr : Turn p i k q) :
    (p.pool l a).setTree (i.id a)
      (Sum.elim (attempt l a i) (fun _ => finish a i (.num k)) (p.reply k)) = q.pool l a := by
  cases tr <;> cases ‹Side› <;>
    simp only [Phase.pool, Side.id, Side.other, update_child] <;> rfl

theorem update_views (tr : Turn p i k q) :
    (p.views V l a t).setView (i.id a) (V.set l (t + k + 1)) = q.views V l a t := by
  cases tr <;> cases ‹Side› <;>
    simp only [Phase.views, Side.id, Side.other, Views.setView, Views.thr_mk, FMap.insert_insert] <;> rfl

private theorem remove {X : Type} (x : X) :
    ((FMap.empty : FMap A X).insert a x).erase a = FMap.empty :=
  FMap.ext_val (funext fun b => by by_cases e : b = a <;> simp [e])

theorem joined_pool (f : Side) :
    (((Phase.both f).pool l a).setTree Thr.main (Tree.ret (.num f.result))).dropThr a =
      (Phase.joined f).pool l a := by
  simp only [Phase.pool, St.addThr, St.setTree, St.dropThr, St.init, St.thr_mk,
    St.lk_mk, St.main_mk, remove]

theorem joined_views (f : Side) :
    let vs := (Phase.both f).views V l a t
    (vs.setView Thr.main (vs.view Thr.main ⊔ vs.view (.inl a))).dropThr a =
      (Phase.joined f).views V l a t := by
  have merge : ((Phase.both f).views V l a t).view Thr.main ⊔
      ((Phase.both f).views V l a t).view (.inl a) = V.set l (t + 2) := by
    simp only [Phase.views, Views.view_setView_self]
    cases f with
    | parent => exact join_views V l (Nat.le_succ (t + 1))
    | child =>
      apply RA.View.sup_eq_left
      intro b
      change (V.set l (t + 1)).ts b ≤ (V.set l (t + 2)).ts b
      simp only [RA.View.set_ts]
      split <;> omega
  dsimp only
  rw [merge]
  simp only [Phase.views, Views.dropThr, Views.init, Views.setView, Views.main_mk,
    Views.thr_mk, Views.lk_mk, remove]

end SSA.CASCounterPair.Proofs

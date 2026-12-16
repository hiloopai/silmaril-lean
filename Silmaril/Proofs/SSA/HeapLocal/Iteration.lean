module

public import Silmaril.SSA.HeapLocal.Iteration.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

theorem iter_fix (f : K X (plus Y X)) : iter f = step f (iter f) := by
  have h := iter_union f
  have hs : UnionGraph (fun n => approx f (n + 1)) (step f (iter f)) :=
    union_kc_right f ((UnionGraph.const _).copair h)
  refine below_antisymm (h.least ?_) (hs.least (fun n => h.upper (n + 1)))
  intro n
  cases n with
  | zero => exact zero_below _
  | succ n => exact hs.upper n

theorem iter_least (f : K X (plus Y X)) (u : K X Y) (h : Below (step f u) u) :
    Below (iter f) u := by
  apply (iter_union f).least
  intro n
  induction n with
  | zero => exact zero_below _
  | succ n ih => exact (step_mono f ih).trans h

private theorem post_step (f : K X (plus Y X)) (g : K Y Z) (u : K X Y) :
    kc (step f u) g = kc f (copair g (kc u g)) := by
  rw [step, kc_assoc, copair_kc, unit_kc]

private theorem step_exit (f : K X (plus Y X)) (g : K Y Z) (u : K X Z) :
    step (changeExit f g) u = kc f (copair g u) := by
  rw [step, changeExit, kc_assoc, copair_kc, kc_assoc, ret_kc, ret_kc, injL_copair, injR_copair, kc_unit]

/-- Postcomposition can be moved to the exit branch. -/
theorem iter_natural (f : K X (plus Y X)) (g : K Y Z) :
    kc (iter f) g = iter (changeExit f g) := by
  have h : ∀ n, kc (approx f n) g = approx (changeExit f g) n := by
    intro n
    induction n with
    | zero => exact zero_kc g
    | succ n ih =>
      change kc (step f _) g = step _ _
      rw [post_step, step_exit, ih]
  have he := union_kc_left (iter_union f) g
  rw [funext h] at he
  exact he.unique (iter_union _)

/-- Pure reindexing of the recursive state. -/
theorem iter_uniform (f : K X (plus Y X)) (g : K Z (plus Y Z)) (u : Hom X Z)
    (h : kc f (ret true (changeLoop Y u)) = u.comp g) :
    iter f = u.comp (iter g) := by
  have hs (v : K Z Y) : step f (u.comp v) = u.comp (step g v) := by
    unfold step
    rw [← pre_kc, ← h, kc_assoc, ret_kc, changeLoop, copair_comp, injL_copair]
    rfl
  have he : ∀ n, approx f n = u.comp (approx g n) := by
    intro n
    induction n with
    | zero => exact (pre_zero u).symm
    | succ n ih => exact (congrArg (step f) ih).trans (hs _)
  have hu := (iter_union g).pre u
  rw [← funext he] at hu
  exact (iter_union f).unique hu

private theorem step_fold (f : K X (plus (plus Y X) X)) (u : K X Y) :
    step (kc f (ret true (foldLoop Y X))) u = kc f (copair (copair (HeapLocal.unit true Y) u) u) := by
  rw [step, kc_assoc, ret_kc, foldLoop, copair_comp, injR_copair]
  rfl

/-- Nesting two loops is iteration with the two back edges identified. -/
theorem iter_codiagonal (f : K X (plus (plus Y X) X)) :
    iter (iter f) = iter (kc f (ret true (foldLoop Y X))) := by
  let k := kc f (ret true (foldLoop Y X))
  let a := iter (iter f)
  let v := iter k
  apply below_antisymm
  · apply iter_least
    change Below (kc (iter f) (copair (HeapLocal.unit true Y) v)) v
    rw [iter_natural]
    apply iter_least
    rw [step_exit, ← step_fold]
    exact (iter_fix k) ▸ below_refl v
  · apply iter_least
    have e : a = kc (iter f) (copair (HeapLocal.unit true Y) a) := iter_fix (iter f)
    have he := congrArg (fun u => kc u (copair (HeapLocal.unit true Y) a)) (iter_fix f)
    rw [post_step, ← e, ← step_fold] at he
    change Below (step k a) a
    rw [← he]
    exact below_refl _

theorem iter_forever (X Y : Obj A) : iter (ret true (injR Y X)) = zero X Y := by
  apply below_antisymm _ (zero_below _)
  apply iter_least
  rw [step, ret_kc, injR_copair]
  exact below_refl _

end Silmaril.SSA.HeapLocal.Proofs

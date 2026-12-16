module

public import Silmaril.SSA.HeapLocal.Order.Thms

/-! # Iteration by finite approximations in the partial heap monad -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

@[simp] theorem zero_kc (g : K Y Z) : kc (zero X Y) g = zero X Z :=
  Hom.ext fun _ => Local.ext rfl rfl

@[simp] theorem pre_zero (f : Hom X Y) : f.comp (zero Y Z) = zero X Z :=
  Hom.ext fun x => Local.ext (f.map_fp x) rfl

/-- An exit returns from the loop. A recursive result runs the supplied approximation. -/
noncomputable def step (f : K X (plus Y X)) (q : K X Y) : K X Y :=
  kc f (copair (HeapLocal.unit true Y) q)

noncomputable def approx (f : K X (plus Y X)) : ℕ → K X Y
  | 0 => zero X Y
  | n + 1 => step f (approx f n)

theorem step_mono (f : K X (plus Y X)) {p q : K X Y} (h : Below p q) :
    Below (step f p) (step f q) :=
  below_kc (below_refl _) (below_copair (below_refl _) h)

theorem approx_increasing (f : K X (plus Y X)) : Increasing (approx f) := fun n => by
  induction n with
  | zero => exact zero_below _
  | succ _ ih => exact step_mono f ih

/-- Divergence and any finite undefined step yield the unique bottom at the initial heap. -/
noncomputable def iter (f : K X (plus Y X)) : K X Y := limit (approx f)

theorem iter_union (f : K X (plus Y X)) : UnionGraph (approx f) (iter f) :=
  union_limit _ (approx_increasing f)

theorem iter_hits (f : K X (plus Y X)) (x : X) (r : Res A Y) :
    Hits (iter f) x r ↔ ∃ n, Hits (approx f n) x r :=
  iter_union f x r

/-- Change the exit of a loop by a Kleisli arrow. -/
noncomputable def changeExit (f : K X (plus Y X)) (g : K Y Z) : K X (plus Z X) :=
  kc f (copair (kc g (ret true (injL Z X))) (ret true (injR Z X)))

/-- Fold the two recursive alternatives into one. -/
def foldLoop (Y X : Obj A) : Hom (plus (plus Y X) X) (plus Y X) :=
  copair (Hom.id _) (injR Y X)

def changeLoop (Y : Obj A) (u : Hom X Z) : Hom (plus Y X) (plus Y Z) :=
  copair (injL Y Z) (u.comp (injR Y Z))

end Silmaril.SSA.HeapLocal

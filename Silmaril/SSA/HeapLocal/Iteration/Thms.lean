module

public import Silmaril.SSA.HeapLocal.Iteration.Defs

import Silmaril.Proofs.SSA.HeapLocal.Iteration

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

theorem iter_fix (f : K X (plus Y X)) : iter f = step f (iter f) :=
  Proofs.iter_fix f

theorem iter_least (f : K X (plus Y X)) (u : K X Y) (h : Below (step f u) u) :
    Below (iter f) u :=
  Proofs.iter_least f u h

/-- Postcomposition can be moved to the exit branch. -/
theorem iter_natural (f : K X (plus Y X)) (g : K Y Z) :
    kc (iter f) g = iter (changeExit f g) :=
  Proofs.iter_natural f g

/-- Pure reindexing of the recursive state. -/
theorem iter_uniform (f : K X (plus Y X)) (g : K Z (plus Y Z)) (u : Hom X Z)
    (h : kc f (ret true (changeLoop Y u)) = u.comp g) :
    iter f = u.comp (iter g) :=
  Proofs.iter_uniform f g u h

/-- Nesting two loops is iteration with the two back edges identified. -/
theorem iter_codiagonal (f : K X (plus (plus Y X) X)) :
    iter (iter f) = iter (kc f (ret true (foldLoop Y X))) :=
  Proofs.iter_codiagonal f

theorem iter_forever (X Y : Obj A) : iter (ret true (injR Y X)) = zero X Y :=
  Proofs.iter_forever X Y

end Silmaril.SSA.HeapLocal

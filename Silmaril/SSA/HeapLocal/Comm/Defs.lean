module

public import Silmaril.SSA.HeapLocal.Laws.Thms

/-! # The two evaluation orders of Neel Krishnaswami's heap note §4.4 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A]

noncomputable def parallel (b : Bool) (X Y : Obj A) :
    Hom (tensor (T b X) (T b Y)) (T b (tensor X Y)) :=
  (costrength b X (T b Y)).comp (extend (strength b X Y))

noncomputable def reverse (b : Bool) (X Y : Obj A) :
    Hom (tensor (T b X) (T b Y)) (T b (tensor X Y)) :=
  (strength b (T b X) Y).comp (extend (costrength b X Y))

end Silmaril.SSA.HeapLocal

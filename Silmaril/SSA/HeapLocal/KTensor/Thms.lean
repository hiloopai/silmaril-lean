module

public import Silmaril.SSA.HeapLocal.KTensor.Defs

import Silmaril.Proofs.SSA.HeapLocal.KTensor

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool} {X X' X'' Y Y' Y'' : Obj A}

theorem rctx_kc (f : Arr b X X') (g : Arr b X' X'') (Y : Obj A) :
    rctx (kc f g) Y = kc (rctx f Y) (rctx g Y) :=
  Proofs.rctx_kc f g Y

theorem ktensor_right_left (f : Arr b X X') (g : Arr b Y Y') :
    ktensor f g = kc (rctx f Y) (ctx X' g) :=
  Proofs.ktensor_right_left f g

theorem ktensor_left_right (f : Arr b X X') (g : Arr b Y Y') :
    ktensor f g = kc (ctx X g) (rctx f Y') :=
  Proofs.ktensor_left_right f g

theorem ktensor_comp (f : Arr b X X') (g : Arr b Y Y') (h : Arr b X' X'') (k : Arr b Y' Y'') :
    kc (ktensor f g) (ktensor h k) = ktensor (kc f h) (kc g k) :=
  Proofs.ktensor_comp f g h k

theorem rctx_braid (f : Arr b X X') (Y : Obj A) :
    kc (rctx f Y) (ret b (swap X' Y)) = kc (ret b (swap X Y)) (ctx Y f) :=
  Proofs.rctx_braid f Y

theorem ctx_braid (X : Obj A) (g : Arr b Y Y') :
    kc (ctx X g) (ret b (swap X Y')) = kc (ret b (swap X Y)) (rctx g X) :=
  Proofs.ctx_braid X g

end Silmaril.SSA.HeapLocal

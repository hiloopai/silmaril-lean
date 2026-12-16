module

public import Silmaril.SSA.HeapLocal.KTensor.Thms

import Silmaril.Proofs.SSA.HeapLocal.KCoherence

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool} {X X' Y Y' Z Z' : Obj A}

theorem ctx_unitor (f : Arr b X Y) :
    kc (ctx (HeapSlice.unit A (Heap A)) f) (ret b ((laws A (Heap A)).leftUnitor Y).hom) =
      kc (ret b ((laws A (Heap A)).leftUnitor X).hom) f :=
  Proofs.ctx_unitor f

theorem rctx_unitor (f : Arr b X Y) :
    kc (rctx f (HeapSlice.unit A (Heap A))) (ret b ((laws A (Heap A)).rightUnitor Y).hom) =
      kc (ret b ((laws A (Heap A)).rightUnitor X).hom) f :=
  Proofs.rctx_unitor f

theorem ktensor_assoc (f : Arr b X X') (g : Arr b Y Y') (h : Arr b Z Z') :
    kc (ktensor (ktensor f g) h) (ret b (reassoc X' Y' Z')) =
      kc (ret b (reassoc X Y Z)) (ktensor f (ktensor g h)) :=
  Proofs.ktensor_assoc f g h

end Silmaril.SSA.HeapLocal

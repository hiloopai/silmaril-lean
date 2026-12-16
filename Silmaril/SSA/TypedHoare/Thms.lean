module

public import Silmaril.SSA.TypedHoare.Sequential.Thms
public import Silmaril.SSA.TypedHoare.ReleaseAcquire.Thms

/-! # Typed Hoare logics for Neel Krishnaswami's SSA

The standard model discharges the general soundness hypotheses.
Use the individual headers for the model-parametric results.
-/

public section

namespace Silmaril.SSA.TypedHoare

open _root_.SSA SSA.Ref Silmaril.Logic.Hoare.Typed

variable {A : Type} [DecidableEq A] [Infinite A]

instance Sequential.sound_std (F : Frontend (Sequential.Region (Std.model A)))
    (E : EffAlg (Std.model A)) : Sound (Sequential.proofs F (Std.specs A) E) :=
  Sequential.sound F Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim)

instance Concurrent.sound_std (F : Frontend (Concurrent.Region (Std.thr A)))
    (E : CEffAlg (Std.thr A)) (Ax : CAx (Std.thr A)) : Sound (Concurrent.proofs F (Std.specs A) E Ax) :=
  Concurrent.sound F Std.equivariant Heap.w1 Std.noInvent Std.w2 Std.localAct Std.specs_valid

end Silmaril.SSA.TypedHoare

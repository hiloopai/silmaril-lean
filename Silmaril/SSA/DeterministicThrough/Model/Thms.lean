module

public import Silmaril.SSA.DeterministicThrough.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.Compatibility.Thms

/-! Neel Krishnaswami's §7.14 (T6) on models with single-witness composition. -/

public section

namespace SSA.Pool

open Nom Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A W X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {D : Finset A}

section

variable {S : Sig} {B : S.BaseDes} {H : S.ThrDes} [NomSepAlg A W]
  {I : Model A B W} {T : ThrModel I.toInterpretation H} {c : T.Tr X} {p : Part A W T.Fml}
  (hw : NomSepAlg.W1 A W) (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
  (hm : ∀ a, I.Mt.PersAct a) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
  (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T)

include hw he hi hm h0 seq loop

/-- (T6) If single witnesses compose, inductive determinacy gives clean replay. -/
theorem DetThruDone.of_model (hc : Supports (↑D : Set A) c)
    (det : V4b3f8f5b.SC.Pool.DetR I.Mt T.sem D c p) : DetThruDone I.Mt T.sem D c p :=
  DetThruDone.of_single hw he T.sem_smul hi hm h0 hc
    ((V4b3f8f5b.SC.Pool.DetR.iff_single seq loop).mp det)

/-- (T6) The same model laws give replay from every empty endpoint. -/
theorem DetThru.of_model (hc : Supports (↑D : Set A) c)
    (det : V4b3f8f5b.SC.Pool.DetR I.Mt T.sem D c p) : DetThru I.Mt T.sem D c p :=
  (DetThruDone.of_model hw he hi hm h0 seq loop hc det).thru

end

variable {c : (thr A).Tr X} {p : Part A (Heap A) (thr A).Fml}

/-- (T6) All supported inductively deterministic SC heap threads satisfy the
revised condition. No composition or part-support hypothesis remains. -/
theorem DetThruDone.standard (hc : Supports (↑D : Set A) c)
    (det : V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D c p) :
    DetThruDone (model A).Mt (thr A).sem D c p :=
  DetThruDone.of_single Heap.w1 mt_equivariant (thr A).sem_smul mt_noInvent
    (Model.mt_persAct SSA.Std.localActD16 Heap.w1) mt_not_blocked hc
    (V4b3f8f5b.SC.Pool.DetR.standard_iff.mp det)

/-- (T6) Historical endpoint replay on the standard SC heap. -/
theorem DetThru.standard (hc : Supports (↑D : Set A) c)
    (det : V4b3f8f5b.SC.Pool.DetR (model A).Mt (thr A).sem D c p) :
    DetThru (model A).Mt (thr A).sem D c p :=
  (DetThruDone.standard hc det).thru

end SSA.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (of_model standard)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (of_model standard)
end SSA.SC.Pool.DetThruDone

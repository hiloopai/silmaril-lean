module

public import Silmaril.SSA.OuterSoundness.RA.Spin

/-! # Allocation and locks in Neel Krishnaswami's concurrent SSA -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (root : A) {m : Memory A}

/-- Erase allocate(7), read, free. The input may have arbitrary well-formed history. -/
theorem allocator (hw : m.WF) :
    Agreement root (startAt root (prog3.den PUnit.unit) m)
      (startAt root ((exit7 (Γ := [])).den PUnit.unit) m) :=
  closed (prog3_eq false).toCDer (Entry.empty root hw) ⟨rfl, rfl⟩

/-- There is an actual RA execution with the observation of returning 7 on the original heap. -/
theorem allocator_returns (hw : m.WF) :
    Returns root (startAt root (prog3.den PUnit.unit) m) (Res.mk ∅ (Val.num 7, m.heap)) :=
  ((allocator root hw).returns _).mpr ⟨∅, _, _, ⟨.refl _, exit7_done root m⟩, rfl⟩

theorem privateLock_agrees {l : sig.LTy} {L : LTyR (thr A).parts [] l}
    {t : CTm (thr A) [] l .reg} {ε : (eff A).E []}
    (ht : CDer (specs A) (eff A) (ax A) (.reg .part L t (Ref.obsA (thr A) [] ⊤ ∅) ε))
    (hw : m.WF) :
    Agreement root (startAt root ((privateLock t).den PUnit.unit) m) (startAt root (t.den PUnit.unit) m) :=
  closed (privateLock_eq ht) (Entry.empty root hw) ⟨rfl, rfl⟩

/-- Both RA lock tables agree despite the spin divergence in `spin_separates`. -/
theorem lock_erasure (hw : m.WF) :
    Agreement root (startAt root ((privateLock (exit7 (Γ := []))).den PUnit.unit) m)
      (startAt root ((exit7 (Γ := [])).den PUnit.unit) m) :=
  privateLock_agrees root exit7_der.toCDer hw

/-- The same rewrite around a program with a shared lock and a writing child. -/
theorem shared_lock (hw : m.WF) :
    Agreement root (startAt root ((privateLock prog2).den PUnit.unit) m)
      (startAt root (prog2.den PUnit.unit) m) :=
  privateLock_agrees root (prog2_der .part).toCDer hw

/-- Totality uses the separate total typing. Every finite spin prefix can still
complete, by `RAModelBridge.Spin.completion`, even though a retry is reachable. -/
theorem shared_lock_total (hw : m.WF) :
    Total root (startAt root ((privateLock prog2).den PUnit.unit) m) m.heap
      (Machine.plus (exitPostT post2)) := by
  obtain ⟨_, ht⟩ := privateLock_der (prog2_der (𝔸 := A) .tot).toCDer
  exact total ht (Entry.empty root hw) ⟨rfl, rfl⟩

end SSA.OuterSoundness.RA

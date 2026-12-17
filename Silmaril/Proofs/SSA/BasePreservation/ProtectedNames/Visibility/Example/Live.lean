module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Example.Scratch

/-! Supply the strictly partial representative to promotion. The original
empty-heap location inhale has no typing at the restricted exit. -/

public section
namespace SSA.BasePreservation.Visibility.Example.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]

theorem visible (γ : (model N).env []) : ¬ IsolatedCell.Hidden (returnedName N []) γ := by
  rintro ⟨y, a, w, _, hw, h⟩
  have e : w = emp := hw.2
  rw [e] at h
  exact Finset.notMem_empty y h.1

theorem comparison : Proven (ProducerTest.fresh (Generation.Test.code N)) := by
  let p := Generation.Test.code N
  let R := (p.P.wk (A := Addr)).and .fresh
  let X := LTyR.arr Addr (Assn.top (I := model N) (Γ := [Addr, Addr])) .one
  have closed := covered_of_noReplace (mono (ghost_closed N) (fun _ h => h.2))
  have d : Proven (ProtectedNames.trial p) := ProtectedNames.trial_iff.mpr
    (.subEffectReg (closed.weaken Addr) ⟨False.elim, False.elim, fun _ => trivial⟩)
  have t : Proven (.reg .tot X (.inhale Addr .emp (temporary N [Addr])) R Fx.nbOnly) :=
    .narrowReg d (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  obtain ⟨b, e⟩ := scratch N
  have en : R.Entails .emp := fun _ _ h => h.1
  have k : Proven (.eqReg X (separated N) (.new (temporary N [Addr])) R) :=
    .conseqEq (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) en
  exact Visibility.fresh (p := p) (fun γ _ => visible N γ) d (.conseq b en)
    ((Generation.head t).2.transReg k.symmReg)

end SSA.BasePreservation.Visibility.Example.Proofs

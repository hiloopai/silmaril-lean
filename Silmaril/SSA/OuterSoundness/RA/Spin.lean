module

public import Silmaril.SSA.OuterSoundness.RA.Locks

import Silmaril.Proofs.SSA.OuterSoundness.RA.Spin

/-! # An unfair CAS execution of a derivable equation in Neel Krishnaswami's SSA -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {l : sig.LTy}

/-- Three advancing turns reach a failed probe on the second acquisition. -/
theorem privateLock_retry (root : A) (m : Memory A) (t : CTm (thr A) [] l .reg) :
    CanRetry root (Spin.encode (startAt root ((privateLock t).den PUnit.unit) m)) :=
  Proofs.privateLock_retry root m t

/-- An immediate numerical return requires no scheduler turn. -/
theorem exit7_done (root : A) (m : Memory A) :
    (startAt root ((exit7 (Γ := [])).den PUnit.unit) m).pool.Done (Val.num 7) :=
  Proofs.exit7_done root m

/-- The closed rewrite can remove an unfair infinite execution. -/
theorem spin_separates (root : A) (m : Memory A) :
    Spin.Diverges root (Spin.encode (startAt root ((privateLock (exit7 (Γ := []))).den PUnit.unit) m)) ∧
    ¬ Spin.Diverges root (Spin.encode (startAt root ((exit7 (Γ := [])).den PUnit.unit) m)) :=
  Proofs.spin_separates root m

end
end SSA.OuterSoundness.RA

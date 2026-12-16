module

public import Silmaril.SSA.OuterSoundness.RA.Equations
public import Silmaril.SSA.OuterSoundness.RA.Programs

import Silmaril.Proofs.SSA.OuterSoundness.RA.Locks

/-! # Removing a private synchronization protocol in Neel Krishnaswami's λ_lab -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ l .reg} {ε : (eff A).E Γ}

/-- Preserve the safety mode. The resulting effect may be weaker. -/
theorem privateLock_der {μ : Mode} (d : CDer (specs A) (eff A) (ax A)
    (.reg μ L r (Ref.obsA (thr A) Γ ⊤ ∅) ε)) :
    ∃ δ, CDer (specs A) (eff A) (ax A) (.reg μ L (privateLock r) (Ref.obsA (thr A) Γ ⊤ ∅) δ) :=
  Proofs.privateLock_der d

/-- Derive removal of the two critical sections and the lock itself. -/
theorem privateLock_eq (d : CDer (specs A) (eff A) (ax A)
    (.reg .part L r (Ref.obsA (thr A) Γ ⊤ ∅) ε)) :
    CDer (specs A) (eff A) (ax A) (.eqReg true L (privateLock r) r (Ref.obsA (thr A) Γ ⊤ ∅)) :=
  Proofs.privateLock_eq d

end SSA.OuterSoundness.RA

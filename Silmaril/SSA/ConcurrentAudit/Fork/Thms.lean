module

public import Silmaril.SSA.ConcurrentAudit.Fork.Defs

import Silmaril.Proofs.SSA.ConcurrentAudit.Fork

/-! New derivation and effect inversion for Neel Krishnaswami's T4
fork–join example. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Fork

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

/-- The sequential endpoint has the effect of return. -/
theorem serial_one :
    CDer (specs A) (eff A) (ax A) (.reg .part (unitExit (thr A) []) (serial A) (pre A) Fx.one) :=
  Proofs.serial_one A

/-- The original fork–join law derives the outer equation, with both endpoints typed. -/
theorem outer :
    CDer (specs A) (eff A) (ax A) (.eqReg true (unitExit (thr A) []) (parallel A) (serial A)
      (pre A)) :=
  Proofs.outer A

/-- At the empty input no predicate holds, including nonblocking.
In particular the parent must be checked at the fresh join. -/
theorem no_effect (π : Pred) (D : Finset A) :
    ¬ EffAt (effSem A) π (unitExit (thr A) []) PUnit.unit D ((parallel A).den PUnit.unit) emp :=
  Proofs.no_effect A π D

/-- The equation cannot be derived with the inner flag. -/
theorem no_inner :
    ¬ CDer (specs A) (eff A) (ax A) (.eqReg false (unitExit (thr A) []) (parallel A) (serial A)
      (pre A)) :=
  Proofs.no_inner A

end SSA.ConcurrentAudit.Fork

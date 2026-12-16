module

public import Silmaril.SSA.OuterSoundness.RA.Defs

/-! # Removing a private synchronization protocol in Neel Krishnaswami's λ_lab -/

@[expose] public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig} {l : sig.LTy}

noncomputable def cycleLock (v : Tm sig .pure Γ (.base .lck)) (r : CTm (thr A) Γ l .reg) :
    CTm (thr A) Γ l .reg := .acquire v (.release v r)

/-- Create an empty private lock, take and release it twice, then destroy it. -/
noncomputable def privateLock (r : CTm (thr A) Γ l .reg) : CTm (thr A) Γ l .reg :=
  .newlock (BodyIn.emp.fml 0)
    (cycleLock (.var .z) (cycleLock (.var .z) (.destroy (.var .z) r.wk)))

end SSA.OuterSoundness.RA

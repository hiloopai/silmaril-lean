module

public import Silmaril.SSA.OuterSoundness.RA.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqExample.Thms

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

/-- Krishnaswami's postcondition for the program returning 1. -/
noncomputable def exitType1 : LTyR (thr A).parts [] (.arr (Ty.base SBase.val)) :=
  LTyR.arr (I := (thr A).parts) (Ty.base SBase.val) ((Ref.obsA (thr A) [Ty.base SBase.val] ⊤ ∅).star post1) Fx.one

/-- Allocate zero, run the writer in the parent, read, free and return. -/
noncomputable def serial1 : CTm (thr A) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 0) (.slet (.lam readFree.wk) child1)

end SSA.OuterSoundness.RA

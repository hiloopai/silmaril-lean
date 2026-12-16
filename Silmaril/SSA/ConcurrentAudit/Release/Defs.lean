module

public import Silmaril.SSA.ConcurrentAudit.Obligation.Thms

/-! A boundary of the semantic observation in Neel Krishnaswami's
`notes/concurrent/model.md` §5.12. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Release

open Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable (A : Type) [DecidableEq A] [Infinite A]

abbrev Γ : Ctx sig := [.base .lck, .base .lck, .base .loc]
abbrev held : Tm sig .pure Γ (.base .lck) := .var .z
abbrev free : Tm sig .pure Γ (.base .lck) := .var (.s .z)

/-- Two disjoint cells cannot have this same address. -/
def conflict : FmlIn (thr A) Γ :=
  let p : BodyIn A Γ := BodyIn.ptAny (.var (.s (.s .z)))
  (p.star p).fml 0

/-- The two lock cells can compose as a part, but the free lock cannot
be registered with any invariant part. -/
def pre : CAssn (thr A) Γ :=
  (heldA 1 one_pos (le_refl 1) held (BodyIn.emp.fml 0)).star
    (lockA 1 one_pos (le_refl 1) free (conflict A))

def term : CTm (thr A) Γ (.arr .unit) .reg :=
  .release held (.destroy free (CTm.retUnit _ _))

end
end SSA.ConcurrentAudit.Release

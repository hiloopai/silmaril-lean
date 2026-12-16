module

public import Silmaril.SSA.RefillCalculus.Core.Thms
public import Silmaril.SSA.RuleCorrespondence.Heap

/-! Three primitive expansions from Neel Krishnaswami's λ_lab, base
§4.8. Omit every optimization of stores, frees and resets. -/

@[expose] public noncomputable section

namespace SSA.RefillCalculus

open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}

def store (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) Γ k .reg) : RTm (model N) Γ k .reg :=
  .op SEOp.write (.pair a v) r.wk

def free (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) Γ k .reg) : RTm (model N) Γ k .reg :=
  .op SEOp.free a r.wk

/-- The three primitives in terms of ghost steps. Their results, apart
from the allocated name, are unit and ignored. -/
inductive Expansion : RTm (model N) Γ k .reg → RTm (model N) Γ k .reg → Prop
  | write (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ k .reg) : Expansion (store a v r) (take (ptAny a) (put (pt a v) r))
  | release (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) Γ k .reg) :
      Expansion (free a r) (take (ptAny a) r)
  | alloc (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) k .reg) :
      Expansion (.op SEOp.alloc v r) (.new (put (pt (.var .z) v.wk) r))

/-- Action contracts and freshness are unchanged. The only primitive
equations are expansions with both partial contracts. -/
def primitives (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with ax := fun L r s F => Expansion r s ∧ TypReg L r F ∧ TypReg L s F }

/-- The two disposable-refill forms and the three expansions. -/
def heap (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) := extend (primitives N)

end SSA.RefillCalculus

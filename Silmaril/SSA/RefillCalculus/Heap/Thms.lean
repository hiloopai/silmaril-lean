module

public import Silmaril.SSA.RefillCalculus.Heap.Defs

import Silmaril.Proofs.SSA.RefillCalculus.Heap

/-! Typing and validity of three primitive expansions. Consequences
of Neel Krishnaswami's heap contracts in the smaller refill theory. -/

public section

namespace SSA.RefillCalculus

open Nom SepAlg Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model N)} {L : LTyR (model N) Γ k} {r s : RTm (model N) Γ k .reg}
  {P F : Assn (model N) Γ}

/-- Sound for every judgment, in both modes. -/
theorem heap_sound {j : Judg (model N) E} (h : Der (heap N) E j) : j.Valid :=
  Proofs.heap_sound h

variable (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

/-- Expand an inner store under a discarded unit result. -/
theorem store_wk (r : RTm (model N) Γ k .reg) :
    (store a v r).wk (A := .unit) = store a.wk v.wk r.wk :=
  Proofs.store_wk a v r

theorem free_wk (r : RTm (model N) Γ k .reg) :
    (free a r).wk (A := .unit) = free a.wk r.wk :=
  Proofs.free_wk a r

theorem cell_reset_wk (r : RTm (model N) Γ k .reg) :
    (RTm.havoc (ptAny a) r).wk (A := .unit) = RTm.havoc (ptAny a.wk) r.wk :=
  Proofs.cell_reset_wk a r

/-- Expand a write from the partial contract of its continuation. -/
theorem write_expansion (h : TypReg L r ((pt a v).star F)) :
    Der (heap N) E (.eqReg L (store a v r) (take (ptAny a) (put (pt a v) r)) ((ptAny a).star F)) :=
  Proofs.write_expansion a v h

theorem free_expansion (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (free a r) (take (ptAny a) r) ((ptAny a).star F)) :=
  Proofs.free_expansion a h

theorem alloc_expansion {t : RTm (model N) (.base .loc :: Γ) k .reg}
    (h : TypReg L.wk t ((pt (.var .z) v.wk).star F.wk)) :
    Der (heap N) E (.eqReg L (.op SEOp.alloc v t) (.new (put (pt (.var .z) v.wk) t)) F) :=
  Proofs.alloc_expansion v h

end SSA.RefillCalculus

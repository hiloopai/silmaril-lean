module

public import Silmaril.SSA.RefillCalculus.Heap.Thms

import Silmaril.Proofs.SSA.RefillCalculus.Optimize

/-! Derive the three reset equations and three successive update
optimizations of Neel Krishnaswami's λ_lab, base §§4.7–8. -/

public section

namespace SSA.RefillCalculus

open Nom SepAlg Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model N)} {L : LTyR (model N) Γ k} {r : RTm (model N) Γ k .reg}
  {F : Assn (model N) Γ}

variable (g : EffectSubst E) (a : Tm sig .pure Γ (.base .loc)) (v u : Tm sig .pure Γ (.base .val))

/-- A later refill can overwrite an arbitrary first payload. -/
theorem write_havoc (h : TypReg L r ((ptAny a).star F)) :
    Der (heap N) E (.eqReg L (store a v (RTm.havoc (ptAny a) r))
      (RTm.havoc (ptAny a) r) ((ptAny a).star F)) :=
  Proofs.write_havoc a v h

include g in
/-- Erase a preceding reset when writing the same cell. -/
theorem havoc_write (h : TypReg L r ((pt a v).star F)) :
    Der (heap N) E (.eqReg L (RTm.havoc (ptAny a) (store a v r)) (store a v r) ((ptAny a).star F)) :=
  Proofs.havoc_write g a v h

include g in
/-- Erase a preceding reset when freeing the same cell. -/
theorem havoc_free (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (RTm.havoc (ptAny a) (free a r)) (free a r) ((ptAny a).star F)) :=
  Proofs.havoc_free g a h

include g in
/-- Keep only the last write. -/
theorem write_write (h : TypReg L r ((pt a u).star F)) :
    Der (heap N) E (.eqReg L (store a v (store a u r)) (store a u r) ((ptAny a).star F)) :=
  Proofs.write_write g a v u h

include g in
/-- Erase the final write before freeing. -/
theorem write_free (h : TypReg L r F) :
    Der (heap N) E (.eqReg L (store a v (free a r)) (free a r) ((ptAny a).star F)) :=
  Proofs.write_free g a v h

include g in
/-- Allocate the final payload directly. The continuation can use
the allocated address. No closedness assumption on either payload. -/
theorem alloc_write {t : RTm (model N) (.base .loc :: Γ) k .reg}
    (h : TypReg L.wk t ((pt (.var .z) u.wk).star F.wk)) :
    Der (heap N) E (.eqReg L (.op SEOp.alloc v (store (.var .z) u.wk t)) (.op SEOp.alloc u t) F) :=
  Proofs.alloc_write g v u h

end SSA.RefillCalculus

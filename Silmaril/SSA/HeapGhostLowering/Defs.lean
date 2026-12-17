module

public import Silmaril.SSA.HeapWeakening.Thms

/-! # Eliminating ghost acquisitions in base SSA

Independent results for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11
and S2. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std SepAlg BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Beside any owned input a frame can exclude every offered heap.
No uniform frame or fixed response is required. -/
def Blockable (Q : Assn (model N) (A :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (h : Heap N), ∃ g w, Join h g w ∧
    ∀ a p, p ∈ Q.sat (γ, a) → ∀ t, ¬ Join w p t

variable {l : sig.LTy}

/-- Release and reacquire a footprint. Both reply binders are unused. -/
noncomputable abbrev exchange (U V : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) :=
  RTm.exhale .unit U.wk (.inhale .unit V.wk.wk r.wk.wk)

/-- Eliminate an exact, blockable exchange, a write refill, or arbitrary
cell contents immediately overwritten or freed. -/
inductive Refill : Assn (model N) Γ → Assn (model N) Γ →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | exact (U : Assn (model N) Γ) (r : RTm (model N) Γ l .reg) :
      HeapTypicality.Exact U → Blockable (U.wk (A := .unit)) → Refill U U r r
  | write (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (pt a v) r (.op .write (.pair a v) r.wk)
  | overwrite (a : Tm sig .pure Γ Addr) (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (ptAny a) (.op .write (.pair a v) r.wk) (.op .write (.pair a v) r.wk)
  | free (a : Tm sig .pure Γ Addr) (r : RTm (model N) Γ l .reg) :
      Refill (ptAny a) (ptAny a) (.op .free a r.wk) (.op .free a r.wk)

/-- Directed changes at the head of a region. At a location inhale
the continuation can use the acquired name without restriction. -/
inductive Head : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | pick (r : RTm (model N) (Addr :: Γ) l .reg) : Head (.inhale Addr .emp r) (.new r)
  | allocate (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (Addr :: Γ) l .reg) :
      Head (expand v r) (.op .alloc v r)
  | exchange {U V r t} : Refill U V r t → Head (exchange U V r) t

end SSA.HeapGhostLowering

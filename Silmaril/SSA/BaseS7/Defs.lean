module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived

/-! One-sided typing in Neel Krishnaswami's *ssa-v2*, base assertion calculus.
New Silmaril proofs for S7. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.BaseS7

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard RuleCorrespondence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

/-- Directed heap representations from §4.8. Only total exhale-to-free
needs the adjacency guard. Read/observe also admits a regular iff. -/
inductive Move (m : Mode) : RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | readObserve (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.base .val :: Γ) l .reg) :
      Move m (.op SEOp.read a r) (.observe (.base .val) (pt a.wk (.var .z)) r)
  | observeRead (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.base .val :: Γ) l .reg) :
      Move m (.observe (.base .val) (pt a.wk (.var .z)) r) (.op SEOp.read a r)
  | freeExhale (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.unit :: Γ) l .reg) :
      Move m (.op SEOp.free a r) (.exhale .unit (ptAny a).wk r)
  | exhaleFree (a : Tm sig .pure Γ (.base .loc)) (r : RTm (model N) (.unit :: Γ) l .reg) :
      (m = .tot → ¬ BasePreservation.Expansion.startsInhale r) →
      Move m (.exhale .unit (ptAny a).wk r) (.op SEOp.free a r)
  | writeRefill (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ l .reg) :
      Move m (.op SEOp.write (.pair a v) r.wk)
        (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk r.wk.wk))
  | refillWrite (a : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
      (r : RTm (model N) Γ l .reg) :
      Move m (.exhale .unit (ptAny a).wk (.inhale .unit (pt a v).wk.wk r.wk.wk))
        (.op SEOp.write (.pair a v) r.wk)
  | allocNew (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) l .reg) :
      Move m (.op SEOp.alloc v r) (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk))
  | newAlloc (v : Tm sig .pure Γ (.base .val)) (r : RTm (model N) (.base .loc :: Γ) l .reg) :
      Move m (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) (.op SEOp.alloc v r)

end SSA.BaseS7

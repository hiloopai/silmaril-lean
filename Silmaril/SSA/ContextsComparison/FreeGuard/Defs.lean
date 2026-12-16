module

public import Silmaril.SSA.HeapInterference.Thms
public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms

/-!
# Why concurrent havoc cannot cross free

A new typed counterexample for Neel Krishnaswami’s concurrent equations
§§4.8 and 4.13. See `NOTICES/KrishnaswamiSSA`. Here havoc can only
restore the exact same cell. The input is the two-cell heap of his
earlier parallel example.
-/

@[expose] public section

namespace SSA.ContextsComparison.FreeGuard

open Ref SSA.Std HeapInterference
open scoped ProdAlg

noncomputable section

abbrev ctx : Ctx sig := [.base .loc, .base .loc]
abbrev address : Tm sig .pure ctx (.base .loc) := .var .z

/-- The older address must hold the numeral zero. -/
def footprint : Assn (model ℕ) ctx := (HeapInterference.cell ℕ (some 0)).wk

/-- Free requires a cell at the other address, with any contents. -/
def input : CAssn (thr ℕ) ctx :=
  (liftA (thr ℕ) footprint).star (liftA (thr ℕ) (ptAny address))

/-- The common exit contract requires unit and exactly the older cell. -/
def target : LTyR (thr ℕ).parts ctx (.arr .unit) :=
  .arr .unit (liftA (thr ℕ) footprint).wk Fx.one

abbrev suffix := CTm.retUnit (thr ℕ) (.unit :: ctx)

def havocFirst : CTm (thr ℕ) ctx (.arr .unit) .reg :=
  CTm.havoc footprint (.op SEOp.free address suffix)

def freeFirst : CTm (thr ℕ) ctx (.arr .unit) .reg :=
  .op SEOp.free address (CTm.havoc footprint.wk suffix)

abbrev args : (model ℕ).env ctx := (((), 1), 2)
abbrev heap : Heap ℕ := InhalePar.hStart 1 2

/-- Tree denotations preserve the distinction between the two prefixes. -/
def dropCell (l : ℕ) (r : Code ℕ) : Code ℕ :=
  Tree.bind (Tree.op (freeA l)) fun _ => r

def restore (k : ℕ) (r : Code ℕ) : Code ℕ :=
  giveUp k (some 0) (takeBack k (some 0) r)

end

end SSA.ContextsComparison.FreeGuard

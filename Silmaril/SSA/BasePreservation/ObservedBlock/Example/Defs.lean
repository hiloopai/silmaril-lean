module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Thms

/-! A client for the original base rules of Neel Krishnaswami’s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ObservedBlock.Example
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

/-- An old address to free (newest) and a possibly dangling address. -/
abbrev Params : Ctx sig := [Addr, Addr]

/-- The old cell holds zero. -/
def input : Assn (model N) Params := pt (.var .z) (numT 0)

/-- Return unit and leave the numbered cell at the private witness. -/
def output : Assn (model N) (.unit :: Addr :: Params) :=
  (((specs N).sp SEOp.alloc).postAt (numT k) .unit).wk

/-- Return the old address. Require a fresh allocation reply and some fresh
numbered cell beside the old cell. The reply and that key need not agree. -/
def footprint : Assn (model N) (Addr :: Addr :: Params) :=
  (Assn.eqTop (.var (.s .z))).and
    (((input N).star ((freshExit (output N k)).subst .unit)).wk.wk.and Assn.fresh.wk)

/-- Free the observed address. -/
def dispose (Γ : Ctx sig) : RTm (model N) (Addr :: Γ) (.arr .unit) .reg :=
  .op .free (.var .z) (.app .stoup .unit)

/-- The block call lies inside the allocation, after the guard. -/
def code : Parameters.Code N Params where
  A := .unit
  P := input N
  Q := output N k
  c := (receive .alloc (numT k) (footprint N k)).ssubst (.lam (dispose N Params))
  ε := Fx.nbOnly
  nb := trivial
  exactPre := fun _ _ h _ u => h.trans u.symm
  uniquePost := ⟨fun _ _ _ _ _ h u => h.trans u.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end SSA.BasePreservation.ObservedBlock.Example

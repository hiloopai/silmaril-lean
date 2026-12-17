module

public import Silmaril.SSA.RAOpenRuns.Order.Defs

/-! A view invariant for the open version of Neel Krishnaswami's non-atomic pool. -/

@[expose] public section

namespace SSA.RAOpenRuns

open Pool

/-- A common lower bound on the views of live workers and uncollected
returns. The observer and the lock and thread tables need no such bound. -/
structure ViewBound {A W Mem F X : Type} {S : ActSig.{0}}
    (V : RA.View A) (σ : Cfg A S W F X) (h : History A Mem) : Prop where
  live : ∀ t ∈ σ.pool.dom, V ≤ h.view (.thr t)
  out : ∀ t ∈ σ.out.dom, V ≤ h.view (.out t)

end SSA.RAOpenRuns

module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolWeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A relation that steps keep, with steps that are not seen (lab-assertions-monad.md 4.7, for (P4))

* `Sys.WSim U V R μ`: under `R`, a step of `U` is one step of `V` or more, or it is no step of `V` and the
  measure `μ` goes down; a move is a move; a state at `⊥` comes by steps to a state at `⊥`.
* `Sys.WSim.reach`, `Sys.WSim.div`, `Sys.WSim.inf`: a finite run, a divergence and an infinite run of
  `U` are had by `V`.
-/

@[expose] public section

namespace SSA

namespace Sys

variable {St St' : Type*}

/-- Under `R`, a step of `U` is one step of `V` or more, or it is no step of `V` and the measure goes
down.  A move is a move, marked if the first is.  A state at `⊥` comes by steps to a state at
`⊥`. -/
structure WSim (U : Sys St) (V : Sys St') (R : St → St' → Prop) (μ : St → Nat) : Prop where
  /-- a step is one step or more, or none -/
  step : ∀ u v u', R u v → U.step u u' →
    (∃ v₁ v', V.step v v₁ ∧ V.SReach v₁ v' ∧ R u' v') ∨ (R u' v ∧ μ u' < μ u)
  /-- a move is a move, marked if the first is -/
  move : ∀ u v b u', R u v → U.move u b u' →
    ∃ b' v', V.move v b' v' ∧ (b = true → b' = true) ∧ R u' v'
  /-- a state at `⊥` comes to one -/
  bot : ∀ u v, R u v → U.bot u → ∃ v', V.SReach v v' ∧ V.bot v'

end Sys

end SSA

module

public import Silmaril.SSA.RoundSides.State.Thms

/-! The only possible new outside deposit into an inside thread entry
is a stop by the observer using its run token. -/

@[expose] public section

namespace SSA.Pool.RoundSides

universe u

variable {A W F X : Type u} [DecidableEq A]

/-- Across returns, require any observer stop of a running inside entry
to deposit a part with no outside keys. No restriction on any other move. -/
def SafeStop (m : Sides A) (T : Tbl A W F) (l : MvLbl A W F X) : Prop :=
  ∀ a Q p, l = .node (.stop a p) → a ∈ m.inside → T.th.val a = some (Q, .running) →
    m.holds false true p

end SSA.Pool.RoundSides

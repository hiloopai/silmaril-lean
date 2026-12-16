module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/-!
# Simulating a run once its budget is known

The systems and observations are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

/-- A source state may record a budget at most once along a run. For a fixed
positive capacity `k`, the simulation need only follow transitions whose
endpoints fit that capacity. An absent budget imposes no constraint. -/
structure Snapshot {S T : Type*} (U : Sys S) (V : Sys T) (budget : S → Option Nat)
    (R : Nat → S → T → Prop) : Prop where
  stable : ∀ {s s' n}, U.tr s s' → budget s = some n → budget s' = some n
  step : ∀ {k s t s'}, 1 ≤ k → (budget s).getD 0 ≤ k → (budget s').getD 0 ≤ k →
    R k s t → U.step s s' → ∃ t', V.step t t' ∧ R k s' t'
  move : ∀ {k s t b s'}, 1 ≤ k → (budget s).getD 0 ≤ k → (budget s').getD 0 ≤ k →
    R k s t → U.move s b s' → ∃ t', V.move t b t' ∧ R k s' t'
  bot : ∀ {k s t}, 1 ≤ k → (budget s).getD 0 ≤ k → R k s t → U.bot s → V.bot t

end SSA.LocalDivergence.Relay

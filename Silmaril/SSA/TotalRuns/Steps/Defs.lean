module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/total-runs.md` §6
(`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`). Independent Silmaril proofs.
See `docs/ssa/ssa-v2/comparisons/total-runs.md`. -/

@[expose] public section
namespace SSA.TotalRuns

/-- Infinitely many internal steps on one run. Each next step may follow an
arbitrary finite prefix, including marked or unmarked observer moves. -/
def InfSteps {Y : Type*} (L : Sys Y) (s : Y) : Prop :=
  ∃ I : Y → Prop, I s ∧ ∀ x, I x → ∃ y z, L.Reach x y ∧ L.step y z ∧ I z

/-- (T-fin), without validity. No run visits bottom or takes infinitely
many internal steps. Observer starvation and deadlock are separate tests. -/
def FiniteSteps {Y : Type*} (L : Sys Y) (s : Y) : Prop :=
  (∀ y, L.Reach s y → ¬ L.bot y) ∧ ¬ InfSteps L s

end SSA.TotalRuns

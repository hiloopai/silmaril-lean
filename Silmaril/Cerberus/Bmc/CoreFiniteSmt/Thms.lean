module

public import Silmaril.Cerberus.Bmc.CoreFiniteSmt.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreFiniteSmt

open Preexec PreexecSmt Silmaril.Logic.Smt

variable {M : MemoryModel} {a bty sym σ : Type} {facts : CoreAdapter.Facts M a bty sym σ}
  {e : Core.Expr M a bty sym} {deps : DependencyCandidates} {p : Preexecution σ}

/-- After successful lowering, the returned script searches exactly the supplied
list for a valuation and finite witness passing the base and ordinary pinned RC11 checks. -/
theorem sat_iff (h : CoreAdapter.lowerPreexec facts e deps = .ok p)
    (metadata : (p : Preexecution σ) → Metadata p) (domain : List σ) :
    ∃ s, lowerScript facts e deps metadata domain = .ok s ∧
      (s.Sat ↔ ∃ v ∈ domain, ∃ w : WitnessSmt.Choices (ids p).length,
        WitnessSmt.Passes ((metadata p).fixed v) w) :=
  ⟨_, by simp [lowerScript, h, Except.map], FiniteValuations.sat_iff (metadata p) domain⟩

/-- Decode the RF selectors and clocks of a satisfying model at a passing
listed valuation. The valuation is not a model variable. -/
theorem decode_of_holds (h : CoreAdapter.lowerPreexec facts e deps = .ok p)
    {metadata : (p : Preexecution σ) → Metadata p} {domain : List σ} {s : Script}
    (hs : lowerScript facts e deps metadata domain = .ok s) {ρ : Model} (hm : s.Holds ρ) :
    ∃ v ∈ domain, ∃ hr : @WitnessSmt.InRange (ids p).length ρ,
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
        WitnessSmt.Passes ((metadata p).fixed v) (WitnessSmt.decode ρ hr) := by
  have he : FiniteValuations.script (metadata p) domain = s := by simpa [lowerScript, h, Except.map] using hs
  obtain ⟨v, hv, hp⟩ := (FiniteValuations.holds_iff (metadata p) domain ρ).mp (he.symm ▸ hm)
  exact ⟨v, hv, WitnessSmt.decode_of_holds hp⟩

end Silmaril.Cerberus.Bmc.CoreFiniteSmt

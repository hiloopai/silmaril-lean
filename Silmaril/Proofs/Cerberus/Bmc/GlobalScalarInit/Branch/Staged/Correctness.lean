module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged

open Silmaril.Cerberus.Bmc Preexec
open Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
open Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged
open Silmaril.Logic.Smt

private theorem read_mem {s : Shape} {t : ThreadId} {v : ReadValues} {w : WitnessSmt.Choices Rows}
    (hw : s.Bounded t v w) (r : ReadSite) : v.at r ∈ writeValues s := by
  obtain ⟨_, h, hv⟩ := s.read_from t v w hw r
  apply List.mem_filterMap.mpr
  refine ⟨w.rf r.index, ?_, hv⟩
  rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

theorem cases_complete {s : Shape} {t : ThreadId} {v : ReadValues} {w : WitnessSmt.Choices Rows}
    (hw : s.Bounded t v w) : v ∈ readCases s := by
  apply List.mem_flatMap.mpr
  refine ⟨v.guard, read_mem hw .guard, List.mem_map.mpr ⟨v.result, read_mem hw .result, ?_⟩⟩
  cases v
  rfl

theorem decode {s : Shape} {t : ThreadId} {v : ReadValues} (c : Case s t v) {ρ : Model}
    (h : (script c).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange Rows ρ,
      let w := WitnessSmt.decode ρ hr
      WitnessSmt.Represents ρ w ∧ s.Bounded t v w ∧ s.recover w = some v := by
  obtain ⟨hr, rep, pass⟩ := WitnessSmt.Staged.decode c h
  exact ⟨hr, rep, pass, s.recover_eq t v _ pass⟩

theorem extend {s : Shape} {t : ThreadId} (family : Family s t (readCases s))
    {v : ReadValues} {w : WitnessSmt.Choices Rows} (hw : s.Bounded t v w) :
    ∃ hv : v ∈ readCases s, ∃ τ, (script (family v hv)).Holds τ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations Rows) (WitnessSmt.encode w) τ := by
  exact ⟨cases_complete hw, WitnessSmt.Staged.extend (family v (cases_complete hw)) w hw⟩

theorem sat_iff {s : Shape} {t : ThreadId} (family : Family s t (readCases s)) :
    (∃ (v : ReadValues) (hv : v ∈ readCases s), (script (family v hv)).Sat) ↔
      ∃ v w, s.Bounded t v w := by
  constructor
  · rintro ⟨v, hv, ρ, hh⟩
    obtain ⟨hr, _, pass, _⟩ := decode (family v hv) hh
    exact ⟨v, WitnessSmt.decode ρ hr, pass⟩
  · rintro ⟨v, w, hw⟩
    obtain ⟨hv, τ, hh, _⟩ := extend family hw
    exact ⟨v, hv, τ, hh⟩

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Staged

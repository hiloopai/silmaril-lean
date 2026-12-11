module

public import Silmaril.Formats.Sqlite.Vacuum.Defs
public import Silmaril.Formats.Sqlite.Vacuum.WholePlan.Thms
public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Prepare
public import Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms
public import Silmaril.Formats.Sqlite.Vacuum.TwoRoot.Thms
public import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Thms
public import Silmaril.Formats.Sqlite.Vacuum.DenseRowid.Thms
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Observation

@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

/-- For ordinary output the allocation is ordered and skips the lock page. -/
theorem pageAddress_noMaps {h : File.Header} (hm : h.autoVacuum = false)
    {i j : Nat} (hij : i < j) :
    pageAddress h i ≠ h.lockPage ∧ pageAddress h i < pageAddress h j := by
  simp only [pageAddress, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> omega

/-- The executable `VACUUM INTO` core returns bytes only after re-decoding the
rebuilt image and checking the supported logical observation is unchanged. -/
theorem compactInto_verified {source : Bytes} {opt : Options} {result : Result}
    (_h : compactInto source opt = .ok result) :
    result.outputObservation = result.sourceObservation := by
  exact result.verified

/-- Success relates the actual byte strings at the shared decoding boundary. -/
theorem compactInto_roundTrip {source : Bytes} {opt : Options} {result : Result}
    (h : compactInto source opt = .ok result) :
    ∃ input output, decodeSupported source = .ok input ∧
      decodeSupported result.bytes = .ok output ∧ output.observation = input.observation :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.compactInto_roundTrip h

end Silmaril.Formats.Sqlite.Vacuum

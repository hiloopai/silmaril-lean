module

public import Silmaril.SSA.SeparationInstitution.Dialects.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dialects

variable {X G : Type} [Nominal Nat X]

/-- Any conflict-free endpoint of any base with any UB policy has an
SC realization, hence is admitted by the selected base and policy. -/
theorem execution_iff (b : Base) (p : Option RacePolicy) (pool : G → State X)
    (i : G) (pre : Set Store) (q : X → Set Store) :
    execution b p i pool pre q ↔ ∀ h ∈ pre, Sound (pool i) h (Native.post q) := by
  constructor
  · intro ht h hh g w aux s es σ' w' s' b' p' split decode log obs ok
    have scPath := (Observations.completed_of_safe (M := scObs s) ok).mp (Base.to_full obs)
    exact ht h hh g w aux s es σ' w' s' split decode log (b.of_sc p scPath) ok
  · intro ht h hh g w aux s es σ' w' s' split decode log obs ok
    exact ht h hh split decode log obs ok

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects

module

public import Silmaril.SSA.SeparationInstitution.Dialects.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Observation
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Frame

/-! # Correspondence on conflict-free logs and equality of the resulting institutions -/

public section

namespace Silmaril.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom
open MemoryDialects MemoryDialects.Typed
open scoped Pointwise

variable {X G N : Type} [Nominal Nat X]

theorem execution_iff (b : Base) (p : Option RacePolicy) (pool : G → State X)
    (i : G) (pre : Set Store) (q : X → Set Store) :
    execution b p i pool pre q ↔ ∀ h ∈ pre, Sound (pool i) h (Native.post q) :=
  Proofs.SSA.SeparationInstitution.Dialects.execution_iff b p pool i pre q

/-- This is equality of the interpretations *guarded by absence of a
conflict*. Nothing is claimed about unguarded feasibility or endpoints. -/
theorem execution_eq (b b' : Base) (p p' : Option RacePolicy) :
    execution (G := G) (X := X) b p = execution b' p' := by
  funext i pool pre q
  exact propext ((execution_iff b p pool i pre q).trans (execution_iff b' p' pool i pre q).symm)

theorem institution_eq (b b' : Base) (p p' : Option RacePolicy) :
    Native.institution (execution (G := G) (X := X) b p) = Native.institution (execution b' p') :=
  congrArg Native.institution (execution_eq b b' p p')

variable {b : Base} {p : Option RacePolicy} {lower : N → G → State X}
  {t : N} {P : G → Set Store} {Q : G → Set (X × Store)}

theorem contract_iff :
    Contract b p lower t P Q ↔ ∀ i h, h ∈ P i → Sound (lower t i) h (Q i) := by
  rw [Contract, Native.implemented_iff, Native.contract_iff]
  simp only [execution_iff, Native.post_fiber]

theorem contract_comp {M : Type} (f : M → N) (r : M) :
    Contract b p (lower ∘ f) r P Q ↔ Contract b p lower (f r) P Q := by
  rw [contract_iff, contract_iff]
  rfl

theorem transfer (hr : ∀ i, Native.Runs I.M.withSched .part (run (lower t i)) (P i) (Q i)) :
    Contract b p lower t P Q :=
  contract_iff.mpr fun i _ hh => Typed.transfer ((Native.runs_iff ..).mp (hr i)) hh

/-- Frame a dialect contract directly. The completed exit supplies
a finite support for its own postcondition via nominal avoidance.
No global support hypothesis on the postcondition is needed. -/
theorem Contract.frame (ht : Contract b p lower t P Q)
    (F : G → Set Store) (sF : G → Finset Nat) (hF : ∀ i, Supports (↑(sF i) : Set Nat) (F i)) :
    Contract b p lower t (fun i => SepAlg.star (P i) (F i)) (fun i => SepAlg.starPost (Q i) (F i)) := by
  apply contract_iff.mpr
  rintro i _ ⟨h, _, hh, hf, hj⟩
  exact Proofs.SSA.SeparationInstitution.Dialects.framed_sound (contract_iff.mp ht i h hh) hj hf (hF i)

variable {i : G} {h g w w' : Store} {aux : Nat → Bool} {s s' : World Slot}
  {es : List (Event Slot)} {σ' : State X} {o o' : Owners}

/-- Race freedom need only be checked on SC-feasible scheduled prefixes. -/
theorem Contract.program (ht : Contract b p lower t P Q) (hh : h ∈ P i)
    (hj : SepAlg.Join h g w) (eq : w.val = decode aux s) (drf : DRF aux (lower t i) w s)
    (log : Schedule aux (lower t i) w es σ' w') (obs : b.observe p s es s') :
    Guarantee (lower t i) w g (Q i) aux es σ' w' s' :=
  Sound.program (contract_iff.mp ht i h hh) hj eq drf log obs

/-- An exclusive ownership certificate for this log suffices. -/
theorem Contract.owned (ht : Contract b p lower t P Q) (hh : h ∈ P i)
    (hj : SepAlg.Join h g w) (eq : w.val = decode aux s) (cert : Owns o es o')
    (log : Schedule aux (lower t i) w es σ' w') (obs : b.observe p s es s') :
    Guarantee (lower t i) w g (Q i) aux es σ' w' s' :=
  Sound.owned (contract_iff.mp ht i h hh) hj eq cert log obs

end Silmaril.SSA.SeparationInstitution.Dialects

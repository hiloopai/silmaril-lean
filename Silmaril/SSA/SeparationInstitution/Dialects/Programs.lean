module

public import Silmaril.SSA.SeparationInstitution.Dialects.Thms
public import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Frame
import Silmaril.Proofs.SSA.SeparationInstitution.Dialects.Observation

/-!
# Whole programs without a conflict filter

Start each compatible whole heap in the canonical dialect world, with
no auxiliary cells. Use every finite observation of the chosen dialect,
including observations introduced by its undefined-behavior policy.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom
open MemoryDialects MemoryDialects.Typed
open scoped Pointwise

variable {X G N : Type} [Nominal Nat X]

def programs (b : Base) (p : Option RacePolicy) : Native.Meaning G Store X (G → State X) :=
  fun i pool pre post => ∀ h ∈ pre, ∀ g w, SepAlg.Join h g w →
    ∀ es σ' w' s', Schedule (fun _ => false) (pool i) w es σ' w' → b.observe p (start w) es s' →
      Guarantee (pool i) w g (Native.post post) (fun _ => false) es σ' w' s'

def Program (b : Base) (p : Option RacePolicy) (lower : N → G → State X)
    (t : N) (P : G → Set Store) (Q : G → Set (X × Store)) : Prop :=
  (Native.room (programs b p) (Native.codeLink lower)).Entails ∅
    (Native.contract P t (fun i => Native.fiber (Q i)))

/-- Race freedom is needed only at the given program's admissible entries. -/
def RaceFreeOn (pool : G → State X) (P : G → Set Store) : Prop :=
  ∀ i h, h ∈ P i → ∀ g w, SepAlg.Join h g w → DRF (fun _ => false) (pool i) w (start w)

variable {b : Base} {p : Option RacePolicy} {lower : N → G → State X}
  {t : N} {P : G → Set Store} {Q : G → Set (X × Store)}

theorem program_iff :
    Program b p lower t P Q ↔ ∀ i h, h ∈ P i → ∀ g w, SepAlg.Join h g w →
      ∀ es σ' w' s', Schedule (fun _ => false) (lower t i) w es σ' w' → b.observe p (start w) es s' →
        Guarantee (lower t i) w g (Q i) (fun _ => false) es σ' w' s' :=
  (Native.implemented_iff ..).trans (Native.contract_iff ..)

/-- Reassociate the heap split, leaving even an unfiltered word intact. -/
theorem Program.frame (ht : Program b p lower t P Q)
    (F : G → Set Store) (sF : G → Finset Nat) (hF : ∀ i, Supports (↑(sF i) : Set Nat) (F i)) :
    Program b p lower t (fun i => SepAlg.star (P i) (F i)) (fun i => SepAlg.starPost (Q i) (F i)) := by
  refine program_iff.mpr fun i _ ⟨h, _, hp, hf, hj⟩ g w hw es σ' w' s' log obs => ?_
  obtain ⟨fg, hfg, split⟩ := SepAlg.join_assoc hj hw
  exact Proofs.SSA.SeparationInstitution.Dialects.guarantee_frame
    (program_iff.mp ht i h hp fg w split es σ' w' s' log obs) hfg hf (hF i)

theorem Contract.all_words (ht : Contract b p lower t P Q) (hd : RaceFreeOn (lower t) P) :
    Program b p lower t P Q :=
  program_iff.mpr fun i h hh g w hj _ _ _ _ log obs =>
    ht.program hh hj (decode_start w) (hd i h hh g w hj) log obs

/-- Prove the program premise structurally, uniformly in all replies. -/
theorem guarded {pool : G → State X} (code : G → Code X) (eq : ∀ i, pool i = St.init (code i))
    {pass : Bool} (check : ∀ i, Guarded pass true (code i)) (hs : ∀ i, HasSupp (code i)) :
    RaceFreeOn pool P := by
  intro i _ _ _ w _
  rw [eq i]
  exact (check i).drf (hs i) w

/-- More endpoints give more obligations. Any dialect program
contract implies the SC contract, without a race-freedom premise. -/
theorem Program.sc (ht : Program b p lower t P Q) : Program .sc none lower t P Q :=
  program_iff.mpr fun i h hh g w hj es σ' w' s' log obs =>
    program_iff.mp ht i h hh g w hj es σ' w' s' log (b.of_sc p obs)

theorem Program.of_full (ht : Program .sc (some .conflicts) lower t P Q) : Program b p lower t P Q :=
  program_iff.mpr fun i h hh g w hj es σ' w' s' log obs =>
    program_iff.mp ht i h hh g w hj es σ' w' s' log (Base.to_full obs)

theorem program_iff_sc (hd : RaceFreeOn (lower t) P) :
    Program b p lower t P Q ↔ Program .sc none lower t P Q :=
  ⟨Program.sc, fun ht => program_iff.mpr fun i h hh g w hj es σ' w' s' log obs =>
    program_iff.mp ht i h hh g w hj es σ' w' s' log ((hd i h hh g w hj).collapse ⟨_, _, log⟩ obs).1⟩

/-- A conflict at a feasible prefix would permit arbitrary final heaps,
contradicting the decoding guarantee even if the postcondition is universal. -/
theorem Program.raceFree (ht : Program b (some .conflicts) lower t P Q) : RaceFreeOn (lower t) P :=
  fun i h hh g w hj => Proofs.SSA.SeparationInstitution.Dialects.drf_of_heap b (lower t i) w
    fun es σ' w' s' log obs => (program_iff.mp ht i h hh g w hj es σ' w' s' log obs).heap

/-- Exact criterion for whole-program validity under full conflict UB. -/
theorem full_iff :
    Program b (some .conflicts) lower t P Q ↔ Program .sc none lower t P Q ∧ RaceFreeOn (lower t) P :=
  ⟨fun ht => ⟨ht.sc, ht.raceFree⟩, fun ⟨ht, hd⟩ => (program_iff_sc hd).mpr ht⟩

/-- With the full conflict policy the base can also be changed in
arbitrary linked sentences and premises, without assuming race freedom. -/
theorem full_institution_eq (b b' : Base) :
    Native.institution (programs (G := G) (X := X) b (some .conflicts)) =
      Native.institution (programs b' (some .conflicts)) := by
  unfold programs
  rw [Proofs.SSA.SeparationInstitution.Dialects.full_observation_eq b,
    Proofs.SSA.SeparationInstitution.Dialects.full_observation_eq b']

end Silmaril.SSA.SeparationInstitution.Dialects

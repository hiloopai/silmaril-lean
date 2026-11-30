module

public import Silmaril.Computability.BusyBeaver.CellularAutomata.Defs
import Silmaril.Proofs.Computability.BusyBeaver.CellularAutomata

public section

namespace Silmaril.Computability.BusyBeaver.CellularAutomata

open Silmaril.Semantics.Cellular.RadiusOne (step evolve)

variable {Q Γ : Type} [Inhabited Γ]

/-- The finite input row encodes the machine initialized with the same input. -/
theorem encode_inputConfig (q : Q) (input : List Γ) :
    encode (inputConfig q input) = inputRow q input :=
  Proofs.encode_inputConfig q input

/-- The exterior of the input and its head is blank. -/
theorem inputRow_eq_blank_of_outside (q : Q) (input : List Γ) (i : Int)
    (hi : i < 0 ∨ (max 1 input.length : Int) ≤ i) :
    inputRow q input i = ⟨default, none⟩ :=
  Proofs.inputRow_eq_blank_of_outside q input i hi

variable (m : Machine Q Γ)

/-- One update executes one machine attempt, creating a halted marker at the old head
exactly when the machine has no instruction. -/
theorem step_encode (c : Config Q Γ) :
    step (localRule m) (encode c) =
      match m.step c with
      | some next => encode next
      | none => encodeHalted c :=
  Proofs.step_encode m c

/-- The final tape and halted head form a fixed point of the cellular automaton. -/
theorem step_encodeHalted (c : Config Q Γ) :
    step (localRule m) (encodeHalted c) = encodeHalted c :=
  Proofs.step_encodeHalted m c

/-- At every time the entire row represents the configuration returned by the bounded
machine runner, with a halted marker when that runner has halted. -/
theorem evolve_encode (n : Nat) (c : Config Q Γ) :
    evolve (localRule m) n (encode c) =
      match m.runFor n c with
      | .running next => encode next
      | .halted _ last => encodeHalted last :=
  Proofs.evolve_encode m n c

/-- The simulation from a finite input and blank exterior. -/
theorem evolve_inputRow (n : Nat) (q : Q) (input : List Γ) :
    evolve (localRule m) n (inputRow q input) =
      match m.runFor n (inputConfig q input) with
      | .running next => encode next
      | .halted _ last => encodeHalted last := by
  rw [← encode_inputConfig, evolve_encode]

theorem hasHalted_evolve_iff (n : Nat) (c : Config Q Γ) :
    HasHalted (evolve (localRule m) n (encode c)) ↔ m.runFrom n c = none :=
  Proofs.hasHalted_evolve_iff m n c

/-- A halted marker is present exactly when the machine has halted within the elapsed time. -/
theorem hasHalted_evolve_iff_within (n : Nat) (c : Config Q Γ) :
    HasHalted (evolve (localRule m) n (encode c)) ↔
      ∃ k, m.FirstHaltFrom c k ∧ k ≤ n :=
  Proofs.hasHalted_evolve_iff_within m n c

/-- The first time a halted marker appears anywhere is the machine's first undefined attempt. -/
theorem firstHalt_evolve_iff (n : Nat) (c : Config Q Γ) :
    (HasHalted (evolve (localRule m) n (encode c)) ∧
      ∀ k < n, ¬ HasHalted (evolve (localRule m) k (encode c))) ↔ m.FirstHaltFrom c n :=
  Proofs.firstHalt_evolve_iff m n c

end Silmaril.Computability.BusyBeaver.CellularAutomata

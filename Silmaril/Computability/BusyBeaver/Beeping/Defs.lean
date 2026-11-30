module

public import Silmaril.Computability.BusyBeaver.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Silmaril.Computability.BusyBeaver

/-- A transition table with a designated source state that emits a signal on exit. -/
structure BeepingMachine (Q Γ : Type) where
  machine : Machine Q Γ
  beepState : Q

namespace BeepingMachine

variable {Q Γ : Type} [Inhabited Γ] [DecidableEq Q] (m : BeepingMachine Q Γ)

/-- Time zero is silent. Attempt `n + 1` beeps if its live source is the beep state.
This includes a halt attempt from that state. -/
def beepAtFrom (start : Config Q Γ) : Nat → Bool
  | 0 => false
  | n + 1 => (m.machine.runFrom n start).any fun c => decide (c.state = m.beepState)

/-- The last beep among the first `fuel` attempts, if one was observed. -/
def lastBeepWithinFrom : Nat → Config Q Γ → Option Nat
  | 0, _ => none
  | fuel + 1, start =>
    let later := (m.machine.step start).bind (lastBeepWithinFrom fuel)
    (later.map Nat.succ).or (if m.beepAtFrom start 1 then some 1 else none)

variable [Inhabited Q]

/-- Whether the given attempt of the blank-tape run beeps. -/
def beepAt (t : Nat) : Bool := m.beepAtFrom Machine.initial t

/-- The last beep observed in the bounded blank-tape run. -/
def lastBeepWithin (fuel : Nat) : Option Nat := m.lastBeepWithinFrom fuel Machine.initial

/-- Every time bound is followed by a beep. -/
def InfinitelyOften : Prop := ∀ cutoff, ∃ t > cutoff, m.beepAt t = true

/-- There is a time bound after which the run emits no beeps. -/
def EventuallySilent : Prop := ∃ cutoff, ∀ t > cutoff, m.beepAt t = false

/-- The run emits no beeps at any time. -/
def NeverBeeps : Prop := ∀ t, m.beepAt t = false

/-- A beep occurs at `t` and the run is silent thereafter. -/
def FinalBeep (t : Nat) : Prop := m.beepAt t = true ∧ ∀ later > t, m.beepAt later = false

/-- The score is the final beep time, with zero for a run that never beeps. -/
def BeepScore (t : Nat) : Prop := m.FinalBeep t ∨ (t = 0 ∧ m.NeverBeeps)

/-- The partial score over the whole run. Its domain is eventual silence. -/
noncomputable def beepScore : Part Nat := ⟨∃ t, m.BeepScore t, Classical.choose⟩

end BeepingMachine

private def Instruction.encode {Q Γ : Type} (i : Instruction Q Γ) : Γ × Bool × Q :=
  (i.write, match i.move with | .left => false | .right => true, i.target)

private theorem Instruction.encode_injective {Q Γ : Type} :
    Function.Injective (Instruction.encode (Q := Q) (Γ := Γ)) := by
  rintro ⟨w, d, q⟩ ⟨w', d', q'⟩ h
  cases d <;> cases d' <;> simp_all [Instruction.encode]

private instance {Q Γ : Type} [Finite Q] [Finite Γ] : Finite (Instruction Q Γ) :=
  Finite.of_injective _ Instruction.encode_injective

instance {Q Γ : Type} [Finite Q] [Finite Γ] : Finite (BeepingMachine Q Γ) :=
  Finite.of_injective (fun m => (m.machine.transition, m.beepState)) (by
    rintro ⟨⟨table⟩, state⟩ ⟨⟨table'⟩, state'⟩ h
    simpa using h)

variable (Q Γ : Type) [Finite Q] [Finite Γ] [Inhabited Q] [Inhabited Γ] [DecidableEq Q]

/-- The scores attained by eventually silent machines on these state and symbol types. -/
noncomputable def beepingScores : Finset Nat := by
  classical
  letI := Fintype.ofFinite (BeepingMachine Q Γ)
  exact Finset.univ.biUnion fun m : BeepingMachine Q Γ => m.beepScore.toOption.toFinset

/-- The maximum beeping score over all tables and beep states of the given types.
The supremum of an empty score set defaults to zero. -/
noncomputable def maxBeepScore : Nat := (beepingScores Q Γ).sup id

end Silmaril.Computability.BusyBeaver

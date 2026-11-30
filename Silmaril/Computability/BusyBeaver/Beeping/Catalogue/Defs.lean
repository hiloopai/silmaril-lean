module

public import Silmaril.Computability.BusyBeaver.Beeping.Defs

/-! # Evidence about beeping traces

Each trace has its own problem type, as in the halting catalogue. Here the
evidence concerns signal times on a fixed trace. Time zero precedes the first
attempt and is silent.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue

/-- An interpretation of a problem as a trace of attempts. -/
structure Format where
  Problem : Type
  beepAt : Problem → Nat → Bool
  zero : ∀ p, beepAt p 0 = false

/-- A trace carries a problem of its own format. -/
structure Point where
  format : Format
  problem : format.Problem

def Point.beepAt (p : Point) (t : Nat) : Bool :=
  p.format.beepAt p.problem t

/-- A native designated-state-exit trace from an explicit start. -/
def native {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) (start : Config Q Γ) : Point :=
  ⟨⟨BeepingMachine Q Γ × Config Q Γ, fun p => p.1.beepAtFrom p.2, fun _ => rfl⟩, m, start⟩

/-- The native blank-tape trace. -/
def blank {Q Γ : Type} [Inhabited Q] [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) : Point :=
  native m Machine.initial

/-- A successful observation retains the actual beep time. -/
structure Occurrence (p : Point) (bound : Nat) where
  time : Nat
  within : time ≤ bound
  beep : p.beepAt time = true

def Point.BeepsWithin (p : Point) (bound : Nat) : Prop :=
  Nonempty (Occurrence p bound)

def Point.QuietWithin (p : Point) (bound : Nat) : Prop :=
  ∀ t ≤ bound, p.beepAt t = false

/-- Silence strictly after this cutoff. The cutoff may itself be a beep time. -/
def Point.SilentAfter (p : Point) (cutoff : Nat) : Prop :=
  ∀ t > cutoff, p.beepAt t = false

def Point.NeverBeeps (p : Point) : Prop :=
  ∀ t, p.beepAt t = false

def Point.InfinitelyOften (p : Point) : Prop :=
  ∀ cutoff, ∃ t > cutoff, p.beepAt t = true

/-- The observation type records the scope of the attached evidence. -/
inductive Observation (p : Point)
  | occurredWithin (bound : Nat) (evidence : Occurrence p bound)
  | quietWithin (bound : Nat) (evidence : p.QuietWithin bound)
  | silentAfter (cutoff : Nat) (evidence : p.SilentAfter cutoff)
  | neverBeeps (evidence : p.NeverBeeps)
  | infinitelyOften (evidence : p.InfinitelyOften)
  | unclassified

structure Row where
  name : String
  point : Point
  observation : Observation point

/-- Align the source's positive attempts with a suffix of the target's trace. -/
structure TraceMap (source target : Point) where
  offset : Nat
  agrees : ∀ t, target.beepAt (offset + (t + 1)) = source.beepAt (t + 1)

/-- The second map's offset locates the first map's target in the final trace. -/
def TraceMap.comp {p q r : Point} (pq : TraceMap p q) (qr : TraceMap q r) : TraceMap p r where
  offset := qr.offset + pq.offset
  agrees t := by
    rw [Nat.add_assoc]
    exact (qr.agrees (pq.offset + t)).trans (pq.agrees t)

end Silmaril.Computability.BusyBeaver.BeepingCatalogue

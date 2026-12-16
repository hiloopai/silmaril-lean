module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Thms

/-! # Infinite mixed runs at Neel Krishnaswami's SSA scheduler

New interpretation of *ssa-v2*, pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. Each stream has one state at each cut.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB MixedScheduler
abbrev Tick := Control.Tick Nat (Action Nat)

def ticks (k : Nat → Tick) : Nat → List Tick
  | 0 => []
  | n + 1 => ticks k n ++ [k n]

def visible (k : Nat → Tick) (n : Nat) := Visible.events (ticks k n)

/-- Silent SSA lock steps leave the Sail memory alone. A visible buffered
turn can include finitely many independent flushes on either side. -/
def lift {S : Type} (step : S → Action Nat → S → Prop) (s : S) : Tick → S → Prop
  | .effect _ a, v => step s a v
  | .silent _, v => v = s
  | .env, _ => False

def Follows {S : Type} (step : S → Action Nat → S → Prop) (k : Nat → Tick) (s : Nat → S) :=
  ∀ n, lift step (s n) (k n) (s (n + 1))

variable {X : Type} [SSA.Nom.Nominal Nat X]

def ControlPath (root : Nat) (q : Nat → State X) (k : Nat → Tick) :=
  ∀ n, (Protocol.schedule (program root)).Tr (q n) (k n) (q (n + 1))

/-- One unbroken stream of full machine states. The TSO observation at
undrained cuts includes the unpropagated writes of the exclusive owner. -/
def MemoryPath (b : RaceLadder.Model) (q : Nat → State X) (k : Nat → Tick) (m : Nat → Mem) : Prop :=
  match b with
  | .sc => Follows Protocol.step k m
  | .ra => ∃ s, s 0 = Protocol.RAState.embed (RA.initial (m 0)) ∧ Follows Protocol.RAStep k s ∧
      ∀ n, RA.finalMem (s n).bytes = m n
  | .tso => ∃ s, s 0 = xembed (m 0) ∧ Follows buffered k s ∧ ∀ n, overlay (q n).1.2 (s n) = m n

def Runs (b : RaceLadder.Model) (root : Nat) (q : Nat → State X) (k : Nat → Tick) (m : Nat → Mem) :=
  ControlPath root q k ∧ MemoryPath b q k m

/-- The same first-fault convention as for finite words. -/
def Checked (b : RaceLadder.Model) (p : Policy) (root : Nat) (q : Nat → State X)
    (k : Nat → Tick) (m : Nat → Mem) :=
  Race b p root (q 0) (m 0) ∨ ((∀ n, clean p [] (visible k n) = true) ∧ Runs b root q k m)

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

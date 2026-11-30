module

public import Silmaril.Computability.CollatzTM.Defs
public import Silmaril.Computability.BusyBeaver.Beeping.Defs

@[expose] public section

namespace Silmaril.Computability.CollatzTM.Sequential

open BusyBeaver Turing

/-- The saved track has a permanent anchor at cell zero and unary marks to its right. -/
inductive Saved where
  | empty
  | anchor
  | mark
  deriving DecidableEq, Inhabited

/-- The two tracks share one head. The second track is the per-input machine's scratch tape. -/
abbrev Cell := Saved × Symbol

/-- The direction in `orbit`, `eraseMark`, `eraseBoundary` and `home` records which side of
cell zero the head is on. At cell zero either direction is valid. -/
inductive State where
  | boot
  | seed
  | load
  | copy
  | copyBack
  | enter
  | orbit (inner : CollatzTM.State) (side : Dir)
  | eraseMark (side : Dir)
  | eraseBoundary (side : Dir)
  | home (side : Dir)
  | beep
  | increment
  | incrementBack
  | reload
  deriving DecidableEq, Inhabited

/-- Update the recorded side when crossing away from the saved anchor. -/
def depart (side : Dir) (saved : Saved) (move : Dir) : Dir :=
  if saved = .anchor then move else side

/-- The direction toward cell zero away from the anchor. -/
def toward (side : Dir) : Dir :=
  match side with
  | .left => .right
  | .right => .left

local notation "goL" => fun (w : Cell) (q : State) => some (Instruction.mk w Dir.left q)
local notation "goR" => fun (w : Cell) (q : State) => some (Instruction.mk w Dir.right q)

/-- A single-tape transition table. Load a scratch copy, lift the per-input transitions to its
track, and dispatch the per-input success entry to cleanup. Seek the anchor on the saved track,
exit `beep` once, extend the saved block by one, and reload. -/
def machine : Machine State Cell where
  transition
    | .boot, (.empty, .blank) => goR (.anchor, .blank) .seed
    | .seed, (.empty, .blank) => goL (.mark, .blank) .load
    | .load, (.anchor, .blank) => goR (.anchor, .boundary) .copy
    | .copy, (.mark, .blank) => goR (.mark, .mark) .copy
    | .copy, (.empty, .blank) => goL (.empty, .blank) .copyBack
    | .copyBack, (.mark, s) => goL (.mark, s) .copyBack
    | .copyBack, (.anchor, .boundary) => goR (.anchor, .boundary) .enter
    | .enter, (.mark, .mark) => goL (.mark, .mark) (.orbit .start .left)
    | .orbit inner side, (saved, scratch) =>
      match CollatzTM.machine.transition inner scratch with
      | some i => some ⟨(saved, i.write), i.move, .orbit i.target (depart side saved i.move)⟩
      | none =>
        if inner = .second ∧ scratch = .blank then
          goL (saved, .blank) (.eraseMark (depart side saved .left))
        else none
    | .eraseMark side, (saved, .mark) =>
      goL (saved, .blank) (.eraseBoundary (depart side saved .left))
    | .eraseBoundary side, (saved, .boundary) =>
      goR (saved, .blank) (.home (depart side saved .right))
    | .home _, (.anchor, .blank) => goR (.anchor, .blank) .beep
    | .home side, (saved, .blank) => some ⟨(saved, .blank), toward side, .home side⟩
    | .beep, (.mark, .blank) => goR (.mark, .blank) .increment
    | .increment, (.mark, .blank) => goR (.mark, .blank) .increment
    | .increment, (.empty, .blank) => goL (.mark, .blank) .incrementBack
    | .incrementBack, (.mark, s) => goL (.mark, s) .incrementBack
    | .incrementBack, (.anchor, .blank) => goR (.anchor, .blank) .reload
    | .reload, (.mark, .blank) => goL (.mark, .blank) .load
    | _, _ => none

/-- Signals are emitted on exiting the designated state, using the Busy Beaver observation. -/
def beeping : BeepingMachine State Cell := ⟨machine, .beep⟩

/-- The number of designated-state exits in a finite prefix from an arbitrary configuration.
As with `beepAtFrom`, an undefined attempt in the designated state would count as a beep. -/
def beepCountFrom (start : Config State Cell) : Nat → Nat
  | 0 => 0
  | fuel + 1 => (beeping.beepAtFrom start 1).toNat +
      ((machine.step start).map fun next => beepCountFrom next fuel).getD 0

/-- The number of beeps within the given bound on attempted transitions from the blank tape. -/
def beepCount (fuel : Nat) : Nat := beepCountFrom Machine.initial fuel

/-- The ordinary unaccelerated Collatz orbit visits one, including at iteration zero. -/
def ReachesOne (n : Nat) : Prop := ∃ k, (collatzStep^[k]) n = 1

/-- The blank-tape run emits exactly `k` beeps and is silent thereafter. -/
def EmitsExactly (k : Nat) : Prop :=
  ∃ cutoff, beepCount cutoff = k ∧ ∀ t > cutoff, beeping.beepAt t = false

/-- A positive counterexample smaller than every other positive counterexample. -/
def LeastCounterexample (n : Nat) : Prop :=
  0 < n ∧ ¬ ReachesOne n ∧ ∀ m, 0 < m → m < n → ReachesOne m

end Silmaril.Computability.CollatzTM.Sequential

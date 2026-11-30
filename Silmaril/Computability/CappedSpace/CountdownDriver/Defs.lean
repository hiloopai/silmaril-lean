module

public import Silmaril.Computability.CappedSpace.CountdownHandoff.Defs
public import Silmaril.Computability.CappedSpace.BinaryCountdown.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.CountdownDriver

open Silmaril.Semantics.Operational (StepsN)

namespace Seek

abbrev Position (w : TapeWindow.Window) := Fin w.width

/-- The current and saved positions fit in finite control for a fixed physical
window. A seek never uses tape cells to store either index. -/
structure State (w : TapeWindow.Window) where
  current : Position w
  target : Position w
  deriving DecidableEq

abbrev Config (w : TapeWindow.Window) (Γ : Type) [Inhabited Γ] := BusyBeaver.Config (State w) Γ

variable {w : TapeWindow.Window} {Γ : Type} [Inhabited Γ]

/-- A native seek re-writes the scanned symbol unchanged and moves one cell
toward its saved target. At the target there is no outgoing instruction. -/
def machine (w : TapeWindow.Window) (Γ : Type) [Inhabited Γ] : BusyBeaver.Machine (State w) Γ where
  transition state symbol :=
    if right : state.current.val < state.target.val then
      some ⟨symbol, .right, ⟨⟨state.current.val + 1, Nat.lt_of_le_of_lt right state.target.isLt⟩, state.target⟩⟩
    else if left : state.target.val < state.current.val then
      some ⟨symbol, .left, ⟨⟨state.current.val - 1, by omega⟩, state.target⟩⟩
    else none

def positioned (current target : Position w) (tape : Turing.Tape Γ) : Config w Γ :=
  ⟨⟨current, target⟩, w.position current, tape⟩

def distance (start target : Position w) : Nat := (start.val - target.val) + (target.val - start.val)

/-- Read a symbol at an absolute coordinate despite changes in the head. -/
def cellAt (config : Config w Γ) (p : Int) : Γ := config.tape.nth (p - config.head)

/-- The original physical counter entry, independent of the simulator head. -/
def counterEntry (left right digits : Nat) : Position (CountdownHandoff.workWindow left right digits) :=
  ⟨(CountdownHandoff.workWindow left right digits).left + 1, by
    unfold CountdownHandoff.workWindow TapeWindow.Window.width
    dsimp
    omega⟩

/-- The two seek legs share the counter tape at the turning point. The return
leg starts with the saved simulator position installed in finite control. -/
def CounterTrip (left right digits : Nat) (head : Int) (tape : Turing.Tape Γ) : Prop :=
  let w := CountdownHandoff.workWindow left right digits
  let entry := counterEntry left right digits
  ∃ saved : Position w, ∃ atCounter : Turing.Tape Γ,
    w.position saved = head ∧
    StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance saved entry)
      (positioned saved entry tape) (positioned entry entry atCounter) ∧
    (∀ p, cellAt (positioned entry entry atCounter) p = cellAt (positioned saved entry tape) p) ∧
    StepsN (TapeWindow.WindowStep w (machine w Γ)) (distance entry saved)
      (positioned entry saved atCounter) (positioned saved saved tape)

end Seek

/-- Reference round scheduling with an explicit binary word. Observe a halt
before testing the counter. A live step requires a successful decrement, and
the next invocation checks the successor's cap before observing it. The value
of the counter justifies recursion in Lean. -/
def runBits {Config : Type*} (m : Machine Config) (cap : Nat) (source : Config) (bits : List Bool) : Bool :=
  if m.space source ≤ cap then
    match m.step source with
    | none => m.accept source
    | some target =>
      if _enough : (BinaryCountdown.subtractOne bits).1 = true then
        runBits m cap target (BinaryCountdown.subtractOne bits).2
      else false
  else false
termination_by BinaryCountdown.value bits
decreasing_by
  have positive := (BinaryCountdown.subtractOne_spec bits).1.mp _enough
  rw [(BinaryCountdown.subtractOne_spec bits).2.1]
  omega

variable {Q Γ : Type} [Inhabited Γ]

def decideWindow (w : TapeWindow.Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] : Bool :=
  runBits (TapeWindow.machine w m accept) 0 (some (TapeWindow.initial w))
    (BinaryCountdown.cutoffBits (TapeWindow.count w Q Γ))

end Silmaril.Computability.CappedSpace.CountdownDriver

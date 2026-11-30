module

public import Silmaril.Computability.BusyBeaver.Defs
public import Silmaril.Computability.CappedSpace.Defs

@[expose] public section

namespace Silmaril.Computability.CappedSpace.TapeWindow

/-- The fixed, inclusive window `[-left, right]` of absolute tape positions. -/
structure Window where
  left : Nat
  right : Nat

namespace Window

def width (w : Window) : Nat := w.left + w.right + 1

def Contains (w : Window) (position : Int) : Prop :=
  -(w.left : Int) ≤ position ∧ position ≤ (w.right : Int)

instance (w : Window) (position : Int) : Decidable (w.Contains position) :=
  inferInstanceAs (Decidable (_ ≤ position ∧ position ≤ _))

def position (w : Window) (index : Fin w.width) : Int := (index.val : Int) - w.left

def index? (w : Window) (position : Int) : Option (Fin w.width) :=
  if inside : w.Contains position then
    some ⟨(position + w.left).toNat, by unfold Contains at inside; unfold width; omega⟩
  else none

/-- The index of absolute position zero. -/
def origin (w : Window) : Fin w.width := ⟨w.left, by unfold width; omega⟩

end Window

/-- The entire mutable state of an in-window configuration. -/
structure Config (w : Window) (Q Γ : Type) where
  state : Q
  head : Fin w.width
  cells : Vector Γ w.width

variable {Q Γ : Type} [Inhabited Γ]

/-- The bounded blank-tape start, in the same default state as the native machine. -/
def initial (w : Window) [Inhabited Q] : Config w Q Γ :=
  ⟨default, w.origin, Vector.replicate w.width default⟩

/-- Compute the absolute target of an instruction. -/
def moveHead (direction : Turing.Dir) (position : Int) : Int :=
  match direction with
  | .left => position - 1
  | .right => position + 1

/-- The outer `none` denotes a native halt. `some none` records an attempted
move outside the fixed window, and `some (some target)` is a successful move. -/
def step (w : Window) (m : BusyBeaver.Machine Q Γ) (c : Config w Q Γ) :
    Option (Option (Config w Q Γ)) :=
  (m.transition c.state c.cells[c.head.val]).map fun instruction =>
    (w.index? (moveHead instruction.move (w.position c.head))).map fun head =>
      ⟨instruction.target, head, c.cells.set c.head.val instruction.write c.head.isLt⟩

/-- The guarded simulator uses cap zero. Only the attempted-overflow marker has
measure one. The finite tape width is fixed separately by `w`. -/
def machine (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool) :
    Machine (Option (Config w Q Γ)) where
  step config := config.bind (step w m)
  accept config := config.elim false (fun c => accept c.state)
  space config := config.elim 1 (fun _ => 0)

/-- The native write/move step with an in-window target head. Starting at zero,
requiring this on every edge keeps every head position in the fixed window. -/
def WindowStep (w : Window) (m : BusyBeaver.Machine Q Γ) (source target : BusyBeaver.Config Q Γ) : Prop :=
  m.step source = some target ∧ w.Contains target.head

/-- The native configuration agrees with a finite configuration at every tape
position. Cells outside the fixed window are blank. -/
def Represents (w : Window) (c : Config w Q Γ) (native : BusyBeaver.Config Q Γ) : Prop :=
  native.state = c.state ∧ native.head = w.position c.head ∧
    (∀ i : Fin w.width, native.tape.nth (w.position i - native.head) = c.cells[i.val]) ∧
    ∀ p, ¬ w.Contains p → native.tape.nth (p - native.head) = default

/-- The native head is in the window, and every cell outside it is blank. -/
def Eligible (w : Window) (native : BusyBeaver.Config Q Γ) : Prop :=
  w.Contains native.head ∧ ∀ p, ¬ w.Contains p → native.tape.nth (p - native.head) = default

/-- Finite coding bound. Halting configurations have the same representation
as running configurations. -/
def count (w : Window) (Q Γ : Type) [Fintype Q] [Fintype Γ] : Nat :=
  Fintype.card Q * w.width * Fintype.card Γ ^ w.width

/-- Decide acceptance on the native blank tape while the head stays in `w`. -/
def decide (w : Window) (m : BusyBeaver.Machine Q Γ) (accept : Q → Bool)
    [Inhabited Q] [Fintype Q] [Fintype Γ] : Bool :=
  (machine w m accept).decide 0 (count w Q Γ) (some (initial w))

end Silmaril.Computability.CappedSpace.TapeWindow

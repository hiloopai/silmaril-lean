module

public import Silmaril.Computability.BusyBeaver.Defs
public import Mathlib.Computability.TuringMachine.StackTuringMachine

@[expose] public section

namespace Silmaril.Computability.BusyBeaver

/-- Which source halts are sufficient to stop the composition. -/
inductive Gate
  | both
  | either
  deriving DecidableEq

def Gate.accept : Gate → Bool → Bool → Bool
  | .both, a, b => a && b
  | .either, a, b => a || b

namespace Composition

open Turing

variable {Q R A B : Type} [Inhabited A] [Inhabited B]

/-- Stack indices (right machine, right side of its tape). -/
abbrev Stack := Bool × Bool

/-- A live component keeps its state and scanned symbol in the finite store. -/
structure Store (Q R A B : Type) where
  left : Option (Q × A)
  right : Option (R × B)
  deriving DecidableEq

instance [Inhabited Q] [Inhabited R] : Inhabited (Store Q R A B) :=
  ⟨⟨some (default, default), some (default, default)⟩⟩

abbrev Stmt (Q R A B : Type) := TM2.Stmt (fun _ : Stack => A × B) Unit (Store Q R A B)
abbrev Cfg (Q R A B : Type) := TM2.Cfg (fun _ : Stack => A × B) Unit (Store Q R A B)

/-- Execute one component attempt and continue within the same round. -/
def attempt {S X G : Type} [Inhabited G] (m : Machine X G)
    (side : Bool) (get : S → Option (X × G)) (set : S → Option (X × G) → S)
    (pack : G → A × B) (unpack : A × B → G)
    (next : TM2.Stmt (fun _ : Stack => A × B) Unit S) :
    TM2.Stmt (fun _ : Stack => A × B) Unit S :=
  let instr := fun s => (get s).bind fun (q, a) => m.transition q a
  let move := fun right =>
    TM2.Stmt.push (side, !right) (fun s => pack (((instr s).map Instruction.write).getD default))
      (TM2.Stmt.pop (side, right) (fun s a =>
        set s ((instr s).map fun i => (i.target, (a.map unpack).getD default))) next)
  .branch (fun s => (instr s).isNone) (.load (fun s => set s none) next)
    (.branch (fun s => ((instr s).map Instruction.move) == some .right)
      (move true) (move false))

/-- One round offers one attempted instruction to each source, left first. A halted source
keeps its stacks and has no live store entry. -/
def round (m : Machine Q A) (n : Machine R B) : Stmt Q R A B :=
  attempt m false Store.left (fun s x => { s with left := x }) (fun a => (a, default)) Prod.fst <|
  attempt n true Store.right (fun s x => { s with right := x }) (fun b => (default, b)) Prod.snd <|
  .goto fun _ => ()

/-- At each round boundary, test the gate before issuing another pair of attempts. -/
def tm2 (g : Gate) (m : Machine Q A) (n : Machine R B) : Unit → Stmt Q R A B :=
  fun _ => .branch (fun s => g.accept s.left.isNone s.right.isNone) .halt (round m n)

/-- Blank start with four empty stacks. -/
def initial [Inhabited Q] [Inhabited R] : Cfg Q R A B :=
  TM2.init (false, false) []

/-- Run at most the given number of TM2 transitions. A halt becomes visible when the label
becomes `none`; any subsequent transition returns `none` as its result. -/
def run (g : Gate) (m : Machine Q A) (n : Machine R B) [Inhabited Q] [Inhabited R]
    (fuel : Nat) : Option (Cfg Q R A B) :=
  (fun c => c.bind (TM2.step (tm2 g m n)))^[fuel] (some initial)

/-- Bounded observation using the TM2 clock, including the explicit halt statement. -/
def haltedBy (g : Gate) (m : Machine Q A) (n : Machine R B) [Inhabited Q] [Inhabited R]
    (fuel : Nat) : Prop :=
  (run g m n fuel).any (fun c => c.l.isSome) = false

end Composition
end Silmaril.Computability.BusyBeaver

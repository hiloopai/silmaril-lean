module

public import Silmaril.SSA.MemoryDialects.Typed.Ownership.Thms
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms

/-! # Neel Krishnaswami's two standard concurrent programs -/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects.Typed.Examples

/-- Allocate, give the cell to the child, join, read, free, and return. -/
noncomputable def passing : Code Value :=
  SSA.Tree.forget ((SSA.Std.prog1 (𝔸 := Nat)).den (PUnit.unit : I.env []))

/-- Deposit the cell in a mutex. The critical sections can run in either order. -/
noncomputable def locking : Code Value :=
  SSA.Tree.forget ((SSA.Std.prog2 (𝔸 := Nat)).den (PUnit.unit : I.env []))

def passingLog (a j : Nat) : List (Event Slot) :=
  [.cell 0 a (.alloc (some (.num 0))), .sync 0 (.fork (j + 1)),
   .cell (j + 1) a (.write (some (.num 1))), .sync (j + 1) .finish, .sync 0 (.join (j + 1)),
   .cell 0 a (.read (some (.num 1))), .cell 0 a (.write none), .sync 0 .finish]

def mainSection (a l v : Nat) : List (Event Slot) :=
  [.sync 0 (.acquire l), .cell 0 a (.read (some (.num v))), .sync 0 (.release l)]

def childSection (a l j : Nat) : List (Event Slot) :=
  [.sync (j + 1) (.acquire l), .cell (j + 1) a (.write (some (.num 1))),
   .sync (j + 1) (.release l)]

def lockingLog (a l j : Nat) (childFirst : Bool) : List (Event Slot) :=
  [.cell 0 a (.alloc (some (.num 0))), .sync 0 (.newLock l), .sync 0 (.fork (j + 1))] ++
  (if childFirst then childSection a l j ++ mainSection a l 1
    else mainSection a l 0 ++ childSection a l j) ++
  [.sync (j + 1) .finish, .sync 0 (.join (j + 1)), .sync 0 (.destroy l),
   .cell 0 a (.write none), .sync 0 .finish]

/-- An atomic flag is touched by two successful CAS operations. The data cell
is ordinary. No release/acquire of a mutex or join occurs between accesses. -/
def flagStart : World Slot :=
  World.initial (fun a => if a < 2 then some (some (.num 0)) else none) (fun a => decide (a = 1))

def flagLog : List (Event Slot) :=
  [.sync 0 (.fork 1), .cell 0 0 (.write (some (.num 1))),
   .cell 0 1 (.cas (some (.num 0)) (some (.num 1)) true),
   .cell 1 1 (.cas (some (.num 1)) (some (.num 1)) true), .cell 1 0 (.read (some (.num 1)))]

/-- A complete execution with empty initial and final source heaps. All nine
observations share a physical endpoint, and the source scheduler really exits. -/
def Witness (code : Code Value) (es : List (Event Slot)) (n : Nat) : Prop :=
  ∃ σ s, Schedule (fun _ => false) (SSA.St.init code) SSA.Heap.empty es σ SSA.Heap.empty ∧
    σ.Done (.num n) ∧ s.control.done ∧
    (∀ (b : Base) (p : Option RacePolicy), b.observe p (start SSA.Heap.empty) es s) ∧
    I.M.withSched.Exits (SSA.run (SSA.St.init code)) SSA.Heap.empty (privateNames es)
      (.num n) SSA.Heap.empty

end Silmaril.SSA.MemoryDialects.Typed.Examples

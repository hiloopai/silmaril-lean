module

public import Silmaril.Automata.CA.Defs
public import Init.Data.List.Count

/-! John Conway's Game of Life, as published by Martin Gardner in
*Scientific American* 223(4), 1970, pp. 120–123
(DOI 10.1038/scientificamerican1070-120). The rule and sample coordinates
below are expressed directly in Lean. -/

@[expose] public section
namespace Silmaril.Automata.CA.Life

/-- The eight Moore neighbors, given as offsets from the cell being updated. -/
def moore : List Cell :=
  [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

/-- The count of live neighbors of `p`. -/
def liveNeighbors (config : Config Bool) (p : Cell) : Nat :=
  moore.countP (fun d => config (p.add d))

/-- B3/S23. Three live neighbors suffice for birth or survival. Exactly
two live neighbors preserve the current state. -/
def nextState (alive : Bool) (neighbors : Nat) : Bool :=
  (neighbors == 3) || (alive && (neighbors == 2))

/-- The local update reads the center and its eight Moore neighbors. -/
def rule : BinaryRule where
  offsets := (0, 0) :: moore
  update read :=
    nextState (read ⟨(0, 0), List.mem_cons_self⟩)
      (moore.attach.countP fun d => read ⟨d.val, List.mem_cons_of_mem (0, 0) d.property⟩)
  quiescent := by decide

def block : Pattern := [(0, 0), (1, 0), (0, 1), (1, 1)]

def blinker : Pattern := [(-1, 0), (0, 0), (1, 0)]

def blinkerVertical : Pattern := [(0, -1), (0, 0), (0, 1)]

def glider : Pattern := [(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)]

end Silmaril.Automata.CA.Life

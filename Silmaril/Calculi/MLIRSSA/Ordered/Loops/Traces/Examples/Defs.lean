module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Boundary.Thms
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Defs

/-! # Disabled requests, nested feedback and observable MemRef stores -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces

open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

namespace Restart

open Boundary (model code)

def initial (enabled : Bool) := start model (code enabled) .unit ()

def request (enabled : Bool) : Request model := ⟨⟨_, _, .restart enabled⟩, (.nil, ())⟩

def event : Event model := ⟨request true, .inr (.cons ⟨1⟩ .nil, ())⟩

end Restart

namespace Nested

open Boundary (Op model)

abbrev flag : Row Empty := [.control 2]

def seed : Operands [flag] flag := .cons (.output 0 .head) .nil

/-- Use the argument twice, as restart selector and as next carry. -/
def inner : Code Op [flag] (.control 2 :: flag) :=
  .yield (.cons (.output 0 .head) seed)

def body : Code Op [flag] (.control 2 :: flag) :=
  .feedback seed inner (.yield (.cons (.output (0 : Fin 2) .head) (.cons (.output (0 : Fin 2) .head) .nil)))

def code : Code Op [flag] [] := .feedback seed body (.yield .nil)

def input (i : Fin 2) : Env model [flag] := (.cons ⟨i⟩ .nil, .unit)

def initial (i : Fin 2) := start model code (input i) ()

end Nested

namespace Stores

open Silmaril.MLIR.MemRef (Buffer Word Op ValueType)
open Ordered.Examples (args inputs)

abbrev model (n : Nat) := deterministic (memory n)

abbrev params (n : Nat) : Row (ValueType n) := .control 2 :: args n

/-- The store ignores the selector in position zero. -/
def operands (n : Nat) : Operands [params n] (args n) :=
  .cons (.output 0 (.tail .head)) (.cons (.output 0 (.tail (.tail .head)))
    (.cons (.output 0 (.tail (.tail (.tail .head)))) .nil))

/-- Duplicate the selector, retaining the entire input on the backedge. -/
def next (n : Nat) : Code (Op n) [params n, []] (.control 2 :: params n) :=
  .yield (.cons (.output 0 .head)
    ((Silmaril.SSA.RVSDG.NestedTheta.identityPorts (params n)).map fun _ =>
      Silmaril.SSA.RVSDG.Origin.output (past := [params n, []]) 0))

def body (n : Nat) : Code (Op n) [params n] (.control 2 :: params n) :=
  .prim .store (operands n) (next n)

/-- In selector-one mode, keep writing the same word to the same cell.
The store produces no SSA values. It still emits a labelled event. -/
def code (n : Nat) : Code (Op n) [params n] [] :=
  .feedback (.cons (.output 0 .head) (operands n)) (body n) (.yield .nil)

variable {n : Nat}

def input (flag : Fin 2) (w : Word) (i : Fin n) : Env (model n) [params n] :=
  (.cons ⟨flag⟩ (inputs w i).1, .unit)

def write (w : Word) (i : Fin n) (s : Buffer n) : Event (model n) :=
  ⟨⟨⟨_, _, .store⟩, ((inputs w i).1, s)⟩, .inr (.nil, Fill.put w i s)⟩

def writes (w : Word) (i : Fin n) (s : Buffer n) (t : Nat) : Event (model n) :=
  write w i ((Fill.put w i)^[t] s)

/-- The standard in-bounds store succeeds. Only the separate latch
from the array-fill example faults. -/
abbrev faulty (n : Nat) := deterministic (Fill.model n fun _ => true)

def faultTrace (w : Word) (i : Fin n) (s : Buffer n) : Trace (faulty n) :=
  let s' := Fill.put w i s
  [⟨⟨⟨_, _, .memory .store⟩, ((inputs w i).1, s)⟩, .inr (.nil, s')⟩,
   ⟨⟨⟨_, _, .latch⟩, ((inputs w i).1, s')⟩, .inl (i, s')⟩]

end Stores
end Silmaril.MLIRSSA.Ordered.Loops.Traces

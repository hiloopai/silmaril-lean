module

public import Silmaril.SSA.MemoryDialects.Race.Defs

/-! # Relating SC and TSO at intermediate states -/

@[expose] public section
namespace Silmaril.SSA.MemoryDialects

variable {V : Type}

/-- Only this thread may have pending writes to the address. -/
def Buffered.sole (b : Buffered V) (t a : Nat) : Prop :=
  ∀ u v, (a, v) ∈ b.queue u → u = t

/-- Erase delays in propagation by taking the view of each address's sole writer. -/
structure Realizes (b : Buffered V) (s : World V) : Prop where
  control : b.shared.control = s.control
  cell : ∀ a, ∃ t, b.sole t a ∧ s.heap a = b.view t a

end Silmaril.SSA.MemoryDialects

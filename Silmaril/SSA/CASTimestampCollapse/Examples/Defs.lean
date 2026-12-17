module

public import Silmaril.SSA.CASTimestampCollapse.Defs

/-! Fork timing in Neel Krishnaswami's physical RA machine. The peer is an
ordinary reader. No ownership derivation for this shared access is assumed. -/

@[expose] public section
namespace SSA.CASTimestampCollapse.Examples

open RAV CASViewRefinement

abbrev Program := Tree (thrSig ℕ (Atomic.asig ℕ)).R Unit

noncomputable section

/-- A fresh allocation at time 1, starting with the zero view. -/
def initial (l : ℕ) : Mem ℕ := wr FMap.empty l 1 Nat.zero_lt_one (.num 0) RA.View.zero

/-- Allocate the cell before running the program parameterized by its name. -/
def allocate (body : ℕ → Program) : Program :=
  Tree.node ⟨.inl (.inr .allocAt), .num 0⟩ body

def reader (l : ℕ) : Program :=
  Tree.node ⟨.inl (.inl .read), l⟩ fun _ => Tree.ret ()

/-- The child reads the cell while the main runs `parent`. -/
def spawn (l : ℕ) (parent : Program) : Program :=
  Tree.node ⟨.inr .fork, .unit⟩ (Sum.elim (fun _ => parent) (fun _ => reader l))

def direct (l : ℕ) : Program := spawn l (Tree.ret ())

def early (l : ℕ) : Program := discard l (.num 0) (.num 0) (direct l)

def late (l : ℕ) : Program := spawn l (discard l (.num 0) (.num 0) (Tree.ret ()))

end
end SSA.CASTimestampCollapse.Examples

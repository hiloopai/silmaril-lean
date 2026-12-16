module

public import Silmaril.SSA.FixIgnores.Defs
public import Silmaril.SSA.Krishnaswami.Std.Specs.Defs

/-! # A nondeterministic loop on Neel Krishnaswami’s standard heap

This example is new to Silmaril. See NOTICES/KrishnaswamiSSA for the
source of the calculus and its heap model.
-/

@[expose] public noncomputable section

namespace Silmaril.SSA.FixIgnores.HeapExample

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The loop takes a two-valued argument. The right injection requests one more round. -/
abbrev flag : sig.Ty := .sum .unit .unit

/-- The immutable environment contains one cell address. -/
abbrev ctx : Ctx sig := [.base .loc]

/-- The recursive and final exits accept the same argument type. -/
abbrev label : sig.LTy := .arr flag

/-- Address of the cell held across iterations. -/
abbrev addr (γ : (model 𝔸).env ctx) : 𝔸 := (model 𝔸).val (.var .z : Tm sig .pure ctx (.base .loc)) γ

/-- A heap with exactly one numeric cell. -/
abbrev cell (l : 𝔸) (n : ℕ) := Heap.single l (Val.num n)

/-- Own the cell at the given address, with arbitrary contents. -/
def owns : Assn (model 𝔸) (flag :: ctx) := (ptAny (.var .z)).wk

/-- The remainder of the local heap is empty. External frames are unrestricted. -/
def invariant : LTyR (model 𝔸) ctx label := inv .emp owns

/-- On the right argument, jump back with the left argument. On the left, finish. -/
def dispatch : RTm (model 𝔸) ctx (.prod label label) (.lab label) :=
  .lam (.case (.var .z) (.app (.fst .stoup) (.inl .unit)) (.app (.snd .stoup) (.inl .unit)))

/-- Refill before dispatching. The choice of cell contents is observable. -/
def body : RTm (model 𝔸) ctx (.prod label label) (.lab label) := hv owns dispatch

/-- The exit of one round, including the next argument on a recursive jump. -/
def route : (model 𝔸).ty flag → (model 𝔸).lab (.prod label label)
  | .inl _ => .inl (.inl .unit)
  | .inr _ => .inr (.inl .unit)

end Silmaril.SSA.FixIgnores.HeapExample

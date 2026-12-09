module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Version.Defs

/-! # Read-only captured registers in cyclic RTL tables

`PacketClosed` lets a block read only its incoming parameter. Here blocks may
also read a fixed set `C` of *captured* registers, as long as nothing ever
writes them:

- `Term.binders`, `Body.binders`: the registers a terminator or body
  assigns (`let` targets and `case` binders).
- `ReadOnly C graph`:
  - the entry and every block body assign no register of `C`;
  - no block parameter is in `C`;
  - every block body reads only its parameter and `C`.
- `restore C input store`: the store with every register of `C` reset to
  its initial value in `input`.

On such tables the mutable runner, which carries its store across jumps,
keeps every captured register at its initial value. So it agrees with the
lexical runner, which starts every block from the initial store.
-/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.CFG

universe v w

variable {V K : Type w} {F : Type v} [DecidableEq V]

/-- Registers assigned by a terminator: its `case` binders, recursively. -/
def Term.binders : Term V K F → Finset V
  | .br _ _ => ∅
  | .case _ x t y u => insert x (insert y (t.binders ∪ u.binders))

/-- Registers assigned by a body. -/
def Body.binders : Body V K F → Finset V
  | .let1 x _ β => insert x β.binders
  | .let2 x y _ β => insert x (insert y β.binders)
  | .term τ => τ.binders

namespace Cyclic.Captures

/-- **Read-only captures**: blocks may read `C`, and nothing writes it. -/
def ReadOnly (C : Finset V) (graph : CFG V K F) : Prop :=
  Disjoint graph.entry.binders C ∧ ∀ item ∈ graph.blocks,
    item.2.param ∉ C ∧ Disjoint item.2.body.binders C ∧ item.2.body.toRegion.fv ⊆ insert item.2.param C

/-- Reset the registers of `C` to their initial values. -/
def restore {α : Type w} (C : Finset V) (input store : V → α) : V → α :=
  fun r => if r ∈ C then input r else store r

end Cyclic.Captures

end Silmaril.SSA.LambdaRTL.CFG

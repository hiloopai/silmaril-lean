module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs

@[expose] public section

/-! # The typed body of a declared-local function

`dTypedSets ws js c` is the list of typed writes for the statements `js`, written as `ws` (target
index, value tree), with value cells numbered from `c` in statement order. `dLeaves ws` is the
number of cells they take. These are `pwTypedSets` and `pwLeaves` with any local index as the
target.

`dInvT t` is the type every local and every body cell holds: `numType (int t)`, without an
alias.

`DInv t m base σ` is the body invariant: no uninitialized cell, the store region from `base`
holds `dInvT t` (`StoreInv`), and `x_0, …, x_{m-1}` are bound to cells holding it. `Ext S S'`:
`S'` extends the store `S`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The typed writes, cells numbered from `c` in statement order. -/
def dTypedSets : List (Nat × OpTree) → List (Instr Loc) → Nat → List TypedInstr
  | w :: ws, j :: js, c => w.2.typedSetAt j c :: dTypedSets ws js (c + w.2.leaves)
  | _, _, _ => []

/-- The number of cells the writes' values take. -/
def dLeaves (ws : List (Nat × OpTree)) : Nat := (ws.map (·.2.leaves)).sum

/-- The type of every local and body cell. -/
abbrev dInvT (t : Silmaril.Wasm.IntType) : IValType := ⟨Convert.numType (.int t), none⟩

/-- The body invariant: no uninitialized cell, the store region from `base` holds `dInvT t`,
and `x_0, …, x_{m-1}` are bound to cells holding it. -/
def DInv (t : Silmaril.Wasm.IntType) (m base : Nat) (σ : State) : Prop :=
  σ.uninit = [] ∧ StoreInv σ.store base (dInvT t) ∧ base ≤ σ.store.nodes.size ∧
    ∀ k < m, ∃ l : LocalInfo, σ.locals.lookup (Convert.localName k) = some l ∧
      σ.store.get l.cell = .valtype (dInvT t)

/-- `S'` extends `S`: it is at least as large and agrees on `S`'s cells. -/
def Ext (S S' : Store) : Prop :=
  S.nodes.size ≤ S'.nodes.size ∧ ∀ i, i < S.nodes.size → S'.nodes[i]? = S.nodes[i]?

end Silmaril.Wasm.Wax.Full.Decompile.Param

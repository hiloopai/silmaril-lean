module

public import Silmaril.Logic.BrookesSC.Concrete.Defs
public import Silmaril.X86.MemoryModel.Tso.Defs

/-!
# SC heaps and Brookes SC stores: definitions

Relates the word-granular SC heap step `Silmaril.Memory.SC.Step` (re-exported by
`Silmaril.X86.MemoryModel.Tso`) to the SC store step
`Silmaril.Logic.BrookesSC.Concrete.Store.step` in the **homogeneous, lock-free** world
`world Tid Addr Val`: one value type `Val` at every cell, no mutexes, no external
operations.

* `storeOf h` is the Brookes store with memory `h` (the owner map has an empty domain).
* `EventTrans e s s'` is the store transition of an SC event: a load is the `.plain`
  load primitive returning the loaded value, a store is the `.plain` store primitive,
  and a fence (which has no Brookes primitive) is the identity transition.

Not covered: worlds with per-cell value types, mutexes (`acquire`/`release`) and
external operations; `.scAtomic` accesses agree with `.plain` ones by definition
(`Concrete.primitive_load_mode`, `primitive_store_mode`).
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.BrookesSC

open Silmaril.Logic.BrookesSC Silmaril.Logic.BrookesSC.Concrete

universe u

/-- Threads `Tid`, cells `Addr` all holding `Val`, no mutexes, no external sorts. -/
abbrev world (Tid Addr Val : Type u) : World.{u} where
  Thread := Tid
  Cell := Addr
  Value := fun _ => Val
  Mutex := PEmpty
  ExternalSort := PEmpty
  ExternalReply := fun s => s.elim

variable {Tid Addr Val : Type u}

/-- The Brookes store holding the SC heap `h`. -/
def storeOf (h : Addr → Val) : Store (world Tid Addr Val) := ⟨h, fun m => m.elim⟩

/-- The store transition of one SC event. -/
def EventTrans [DecidableEq Tid] [DecidableEq Addr] :
    Silmaril.Memory.Event Tid Addr Val → Store (world Tid Addr Val) →
      Store (world Tid Addr Val) → Prop
  | .load t x v, s, s' => Store.step (W := world Tid Addr Val) (.load t .plain x) s = some (v, s')
  | .store t x v, s, s' =>
      Store.step (W := world Tid Addr Val) (.store t .plain x v) s = some (⟨⟩, s')
  | .fence _, s, s' => s = s'

end Silmaril.X86.MemoryModel.BrookesSC

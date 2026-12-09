module

public import Silmaril.Process.Mt.Drf.Own.Defs

/-!
# A privately buffered process (example)

A toy ISA `ex`, run by two threads `1` and `2`. Thread `t` at pc `0` stores the byte `1` at
address `t` with a plain `mov` (one store event, so under `tso` the write goes to its store
buffer); at pc `1` it calls `gettid` (a synchronising action: under `tso` it waits for its own
buffer to drain); at pc `2` it has no step. Thread `t` owns byte `t` (`exOwn`). The memory has
no mapping (the toy store does not check permissions; only the memory model matters here).

`Drf/Own/Example/Thms` proves that the fragment's hypotheses hold (`exDisc`), that a TSO run
reaches a configuration in which thread `2` has passed its synchronising `gettid` while thread
`1`'s store is still buffered (`ex_pending`), that `Refine`'s `Reflects` fails along `scTso`
already after one buffered store (`ex_not_reflects_scTso`), and what `Drf/Own` gives instead.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own.Example

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.X86.MemEvent (Event Kind)

/-- The store event of thread `t`: one byte at address `t`. -/
def ev (t : Nat) : Event := ⟨.store, t, 1, false⟩

/-- The memory after thread `t`'s store, from `m`. -/
def stored (t : Nat) (m : Memory) : Memory := { m with bytes := Memory.install m.bytes t [1] }

/-- The toy ISA's steps. -/
inductive ExStep : Nat → Nat → Memory → Unit → UOut Nat Unit → Prop
  | store {t : Nat} {m : Memory} : ExStep t 0 m () (.step 1 (some [ev t]) (stored t m))
  | gettid {t : Nat} {m : Memory} : ExStep t 1 m () (.sys nrGettid [] (fun _ => 2) 2)

/-- The toy ISA. -/
def ex : UIsa Unit where
  St := Nat
  step := ExStep

/-- Thread `t` owns byte `t`. -/
def exOwn : Owner := fun t a => a = t

/-- No primitives. -/
def exP : PrimTable Unit := fun _ => none

/-- The empty memory. -/
def m0 : Memory := ⟨[], {}⟩

/-- The start: threads `1` and `2` at pc `0`. -/
def exC0 : MtCfg ex.St Unit sc.S :=
  ⟨fun t => if t = 1 ∨ t = 2 then some { st := .run (0 : Nat) } else none, m0, {}, (), true, none⟩

end Silmaril.Process.Mt.Own.Example

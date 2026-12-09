module

public import Silmaril.Process.Mt.Drf.Reorder.Defs

/-!
# Reordering TSO runs: one pending entry

`Drf/Reorder` proves that a flush of a pending entry `e` moves before any step that no other
thread's offered action could make touch `e` (`step_flush_comm`). It also proves that right
after `e` is buffered, a hit on it is an SC race (`race_of_fresh_hit`). This file names the run
shape on which that first case extends to a whole run and to an SC endpoint.

The shape is a **window with one pending entry**: thread `u` takes a buffered plain step from an
SC configuration `A` (all buffers empty) that leaves exactly one entry `e` in its buffer. Then
the run continues with `OneStep`s: TSO steps after which `e` is still the only pending entry of
the whole process, and after which `u`'s thread record is unchanged. In such a window:

* `u` takes no step that changes its record. A buffered step of `u` that writes nothing and
  returns `u` to the same state is allowed; it changes nothing;
* every other thread runs **without buffering**: synchronising steps (system calls, primitive
  calls, library steps, locked or fencing steps, steps with no access list) and buffered plain
  steps with no store event. Each of these steps acts on the shared memory, which is that
  thread's whole view;
* no flush happens. The only flush possible would empty `u`'s buffer, and that ends the window.

`Drf/Reorder/Single/Thms` constructs the SC witness that lags such a run by `u`'s one step
(`one_lag`). It then derives three things. No configuration of the window has a `Hit` on `e`
(`one_noHit`). The flush of `e` moves to right after `u`'s step (`one_normal`). The drained
endpoint after the flush is SC-reachable (`one_sc`).

The window is a strong restriction. It is not the general first-race argument of `Drf/Sync`.
That argument needs pending blocks of several steps and several threads; see the module
documentation of `Drf/Reorder/Single/Thms`.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Reorder

open Silmaril.Process.Mt

variable {γ : Type}

/-- The store buffers of a configuration whose only pending entry is `e`, in `u`'s buffer. -/
def oneBuf (u : Nat) (e : BufEntry) : Nat → List BufEntry := upd (fun _ => []) u [e]

/-- **A step of a one-pending-entry window**: a TSO step after which the only pending entry of
the process is still `e`, in `u`'s buffer, and `u`'s thread record has not changed. -/
def OneStep (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (u : Nat) (e : BufEntry)
    (c c' : MtCfg U.St γ tso.S) : Prop :=
  MtStep U tso P base c c' ∧ c'.ms.buf = oneBuf u e ∧ c'.th u = c.th u

end Silmaril.Process.Mt.Reorder

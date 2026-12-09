module

public import Silmaril.Process.Mt.Drf.Own.Dyn.Defs
public import Silmaril.Process.Mt.Drf.Sync.Defs

/-!
# Reordering TSO runs: flushes past steps of other threads

The first-race reordering argument for drained endpoints (`Drf/Sync`) moves each store-buffer
flush back towards the step that buffered it. This file names what one move needs.

* `flushCfg c u e L`: the TSO configuration `c` after flushing thread `u`'s oldest pending
  entry `e` (its buffer is `e :: L`; FIFO, so only the head may be flushed). The entries of
  one plain step are `writesOf es m`, one per store event, in event order: a step with several
  store events is **partially flushed** while some but not all of them have left the buffer.
* `Hit U P c u e`: in `c`, some running thread other than `u` has a possible next action (on
  its own TSO view) that touches (`UOut.Touches`) a byte the entry `e` covers. This is the
  certificate the commutation lemma returns when it cannot commute: it is about the TSO
  configuration, not about any SC configuration.

`Drf/Reorder/Thms` proves that a non-flush step `c → c'` commutes with flushing `u`'s oldest
entry unless `Hit U P c u e` (`step_flush_comm`), with `EvLocal`, `SyncLocal`, `PrimFp` and
`PrimRead` as the locality premises; that it extends to runs; and that when the entry was just
buffered by a step from a drained configuration whose SC image is reachable, a hit is an SC race
(`race_of_fresh_hit`), so the first flush of a fresh step can be moved next to it.

What is not proved, and cannot be in general: a hit on an entry of a **partially flushed**
step. The reading action is then offered on a memory with the step half done, which no SC
configuration need have, so `Race` may never see it (`Drf/Sync/Counter`: `not_drfScPrim`).
-/

@[expose] public section

namespace Silmaril.Process.Mt.Reorder

open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own

variable {γ : Type}

/-- The TSO configuration `c` after flushing thread `u`'s oldest pending entry `e`, its buffer
being `e :: L`. -/
def flushCfg {σ : Type} (c : MtCfg σ γ tso.S) (u : Nat) (e : BufEntry) (L : List BufEntry) :
    MtCfg σ γ tso.S :=
  { c with ms := flushAt c.ms u e L }

/-- **A hit on a pending entry**: in `c`, a running thread other than `u` has a possible next
action, on its TSO view, that touches a byte of the entry `e`. -/
def Hit (U : UIsa γ) (P : PrimTable γ) (c : MtCfg U.St γ tso.S) (u : Nat) (e : BufEntry) :
    Prop :=
  ∃ v r s o, v ≠ u ∧ c.th v = some r ∧ r.st = .run s ∧ U.step v s (tso.view c.ms v) c.g o ∧
    ∃ a, EntCovers e a ∧ o.Touches P r a

/-- A TSO step that is not a flush of thread `u`'s buffer whose head is `e`, and not a flush of
another thread's entry overlapping `e`: the steps a flush of `e` can be moved before. -/
def Movable (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (u : Nat) (e : BufEntry)
    (c c' : MtCfg U.St γ tso.S) : Prop :=
  MtStep U tso P base c c' ∧ ¬ Hit U P c u e ∧
    ∀ ms', tso.silent c.ms ms' → c' = { c with ms := ms' } →
      ∃ w e' L', w ≠ u ∧ c.ms.buf w = e' :: L' ∧ ms' = flushAt c.ms w e' L' ∧
        ∀ a, EntCovers e a → ¬ EntCovers e' a

/-- The TSO configuration right after thread `u` (record `r`) takes a buffered plain step from
the SC configuration `A` (all buffers empty) to state `s'`, buffering the entries `W`. -/
def freshCfg {σ : Type} (A : MtCfg σ γ sc.S) (u : Nat) (r : TRec σ) (s' : σ)
    (W : List BufEntry) : MtCfg σ γ tso.S :=
  { A.toTso with th := setTh A.th u { r with st := .run s' }, ms := ⟨A.ms, upd (fun _ => []) u W⟩ }

end Silmaril.Process.Mt.Reorder

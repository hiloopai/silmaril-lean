module

public import Silmaril.Process.Mt.Drf.Reorder.Single.Defs
public import Silmaril.Process.Mt.Drf.Reorder.Thms
import Silmaril.Proofs.Process.Mt.Drf.Reorder.Single

/-!
# Reordering TSO runs: one pending entry (results)

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Reorder/Single.lean`).

## Setting

Let `A` be an SC configuration reachable from `C0`, in a process that is race free from `C0`
(`RaceFree`). Thread `u` takes a buffered plain step from `A`. Its access list `es` is not a
barrier, touches some byte, and has **exactly one store event**, so the step leaves exactly
one entry `e` (`writesOf es m = [e]`). The run then continues in a one-pending-entry window
(`OneStep`, `Drf/Reorder/Single/Defs`). The window starts at `freshCfg A u r s' [e]`, the
configuration `Drf/Reorder`'s `fresh_step` reaches from `A.toTso`.

The ISA premises are `EvLocal` (exact access lists), `PrimFp` (honest primitive footprints)
and `PrimGhost` (primitives keep the library ghost).

## Results

* **`one_lag`** (construction of the SC prefix witness): every configuration `c` of the window
  is `freshCfg B u r s' [e]` for an SC configuration `B`. `B` is reachable from `C0` and from
  `A`. In `B`, `u` still has record `r`, and its step is still offered with the same entry
  `e`. Each window step of another thread is mirrored by one SC step of the same thread and
  `MtStep` arm (`lag_step`). Race freedom at the witness keeps `u`'s step offered:
  * a step writing `u`'s read set would race with it;
  * so would a library or `base` step, which writes every byte;
  * primitives keep the ghost (`PrimGhost`) and write only their footprints (`PrimFp`).
* **`one_noHit`**: no configuration of the window has a `Hit` on `e`. This is
  `race_of_fresh_hit` applied at the lagging witness: the half-done memory of
  `Drf/Sync/Counter`'s `ty` cannot arise, since there is no second entry.
* **`one_normal`** (trace normalization with `reach_flush_comm`): with `SyncLocal` and
  `PrimRead` as well, the window's steps are `Movable` (`one_movable`). The flush of `e`
  therefore moves to right after `u`'s step. The run becomes `u`'s SC step, then a TSO run
  from the drained image `MtCfg.toTso` of its result, to the same endpoint.
* **`one_sc`** (the SC transfer): if the process is still live at the end of the window, then
  flushing `e` is a TSO step to a drained configuration, and that configuration is
  SC-reachable from `C0`. This needs neither `SyncLocal` nor `PrimRead`: the other threads'
  views in the window are exactly the witness's memory.

## What is not proved

* Windows in which another thread buffers a store, or `u` buffers a second one, are not
  covered. Covering them needs `Drf/Sync`'s pending-block invariant for several blocks: one
  replayed block per lagging thread, each of single-entry steps. A hit on an entry of one
  block must then become a race at a witness where the other thread's offered action, made on
  its own buffered view, is also offered. That step is neither stated nor proved here.
  Single-entry steps rule out `ty`; that they suffice for the general case is **not claimed**.
* A window in which the process ends before the flush (`exit_group`, or a library or `base`
  step ending it) is excluded by `c.Live U`. `u`'s step then has to be placed before the
  ending step in SC. That needs the ending step to stay offered after `u`'s store, a
  `SyncLocal`-type premise. `X86.mtX` is not known to meet `SyncLocal`, and is not expected
  to: whether it takes a `syscall` or a `stop` depends on code bytes outside `UOut.Touches`.
* Nothing is claimed about faults or progress.
-/

@[expose] public section

namespace Silmaril.Process.Mt.Reorder

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.X86.MemEvent (Event readSet writeSet)

variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {C0 A : MtCfg U.St γ sc.S}
  {u : Nat} {r : TRec U.St} {s s' : U.St} {es : List Event} {m : Memory} {e : BufEntry}

/-- **One window step, mirrored at a race-free lagging witness.** -/
theorem lag_step (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    {B : MtCfg U.St γ sc.S} (hnr : ¬ Race U P B) {n : Memory} (ht : B.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s B.ms B.g (.step s' (some es) n))
    (hbar : barrier es = false) (h1 : writesOf es n = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a)
    {c' : MtCfg U.St γ tso.S} (hst : OneStep U P base u e (freshCfg B u r s' [e]) c') :
    c' = freshCfg B u r s' [e] ∨ ∃ B' n', MtStep U sc P base B B' ∧ B'.th u = some r ∧
      U.step u s B'.ms B'.g (.step s' (some es) n') ∧ writesOf es n' = [e] ∧
        c' = freshCfg B' u r s' [e] :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.lag_step hE hF hG hnr ht hr hs hbar h1 hT hst

/-- **The lagging SC witness of a one-entry window.** -/
theorem one_lag (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    ∃ B n, MtReach U sc P base C0 B ∧ MtReach U sc P base A B ∧ B.th u = some r ∧
      U.step u s B.ms B.g (.step s' (some es) n) ∧ writesOf es n = [e] ∧
        c = freshCfg B u r s' [e] :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.one_lag hE hF hG hRF hA ht hr hs hbar h1 hT h

/-- **No hit on the entry anywhere in the window.** -/
theorem one_noHit (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    ¬ Hit U P c u e :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.one_noHit hE hF hG hRF hA ht hr hs hbar h1 hT h

/-- The window's steps are `Movable`. -/
theorem one_movable (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    Relation.ReflTransGen (Movable U P base u e) (freshCfg A u r s' [e]) c :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.one_movable hE hF hG hRF hA ht hr hs hbar h1 hT h

/-- **SC transfer for a one-entry window**: flushing the entry at the end of a live window is a
TSO step to a drained configuration that SC reaches from `C0`. -/
theorem one_sc (hE : EvLocal U) (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (h1 : writesOf es m = [e])
    (hT : ∃ a, readSet es a ∨ writeSet es a) {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c)
    (hl : c.Live U) :
    MtStep U tso P base c (flushCfg c u e []) ∧ (flushCfg c u e []).Drained ∧
      MtReach U sc P base C0 (flushCfg c u e []).ofTso :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.one_sc hE hF hG hRF hA ht hr hs hbar h1 hT h hl

/-- **A one-entry window, normalized**: `u`'s step is an SC step, and the window's endpoint
after the flush is TSO-reachable from the drained image of its result. -/
theorem one_normal (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P) (hR : PrimRead P)
    (hG : PrimGhost P) (hRF : RaceFree U P base C0) (hA : MtReach U sc P base C0 A)
    (hl : A.Live U) (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false)
    (h1 : writesOf es m = [e]) (hT : ∃ a, readSet es a ∨ writeSet es a)
    {c : MtCfg U.St γ tso.S}
    (h : Relation.ReflTransGen (OneStep U P base u e) (freshCfg A u r s' [e]) c) :
    MtStep U sc P base A { A with th := setTh A.th u { r with st := .run s' }, ms := m } ∧
      MtReach U tso P base
        (MtCfg.toTso { A with th := setTh A.th u { r with st := .run s' }, ms := m })
        (flushCfg c u e []) :=
  Silmaril.Proofs.Process.Mt.Reorder.Single.one_normal hE hS hF hR hG hRF hA hl ht hr hs hbar h1
    hT h

end Silmaril.Process.Mt.Reorder

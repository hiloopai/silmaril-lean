module

public import Silmaril.Process.Mt.Drf.Reorder.Defs
import Silmaril.Proofs.Process.Mt.Drf.Reorder

/-!
# Reordering TSO runs: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Reorder.lean`), for every
user ISA `U` with exact access lists (`EvLocal`), local synchronising control (`SyncLocal`),
honest primitive footprints (`PrimFp`) and primitive outcomes that read only their footprints
(`PrimRead`); no race-freedom premise unless stated:

* **`step_flush_comm`** (operational commutation): if thread `u`'s buffer is `e :: L` and
  `c → c'` is a TSO step that no other thread's offered action could make touch `e`
  (`¬ Hit`), and is not a flush of `e` or of an overlapping entry of another thread
  (`Movable`), then flushing `e` first and taking the step after reaches the same
  configuration: `flushCfg c u e L → flushCfg c' u e L'`, with `e` still the head of `u`'s
  buffer in `c'`. Every arm of `MtStep` is covered: `u`'s own buffered steps (its view does
  not see its own flush), other threads' buffered and barrier plain steps (`EvLocal`),
  primitives (`SyncLocal`, `PrimFp`, `PrimRead`), kernel calls (`SyncLocal` and the futex,
  `ptid`, `clear_child_tid` words), library and `base` steps (which touch every byte, so only
  an entry covering nothing passes them), and flushes of disjoint entries;
* `reach_flush_comm`: the same along a run of such steps;
* **`race_of_fresh_hit`**: right after thread `u` buffers a plain step from an SC
  configuration `A`, a hit on any of its entries (all still pending) is a `Race` at `A`;
* **`fresh_flush_comm`**: so, in a race-free process and from an SC-reachable `A`, the first
  flush of a freshly buffered step commutes with any next non-flush step;
* **`fresh_single_sc`**: a fresh step with one store entry, flushed at once, is the image of
  the SC step (`MtCfg.toTso`).

Not proved: the induction that repeats this to a drained endpoint (`Task.drfScPrim`'s
conclusion). Its missing case is a hit on a **partially flushed** step, which `race_of_fresh_hit`
does not cover and which is not a race in general: `Drf/Sync/Counter`'s `ty` meets every premise
of `Task.drfScPrim` and is a counterexample (`not_drfScPrim`).
`Drf/Reorder/Single` carries the first case through a whole window in which the fresh step's one
entry is the only pending entry. There it builds the lagging SC witness (`one_lag`), excludes
hits (`one_noHit`), normalizes the run with `reach_flush_comm` (`one_normal`) and transfers the
drained endpoint to SC (`one_sc`).
-/

@[expose] public section

namespace Silmaril.Process.Mt.Reorder

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.X86.MemEvent (Event)

variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ}

/-- **A flush moves before a step it does not interfere with.** -/
theorem step_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {c c' : MtCfg U.St γ tso.S} {u : Nat} {e : BufEntry} {L : List BufEntry}
    (hb : c.ms.buf u = e :: L) (hm : Movable U P base u e c c') :
    ∃ L', c'.ms.buf u = e :: L' ∧
      MtStep U tso P base (flushCfg c u e L) (flushCfg c' u e L') :=
  Silmaril.Proofs.Process.Mt.Reorder.step_flush_comm hE hS hF hR hb hm

/-- **A flush moves before a run** of steps it does not interfere with. -/
theorem reach_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {c d : MtCfg U.St γ tso.S} {u : Nat} {e : BufEntry} {L : List BufEntry}
    (hb : c.ms.buf u = e :: L) (h : Relation.ReflTransGen (Movable U P base u e) c d) :
    ∃ L', d.ms.buf u = e :: L' ∧
      MtReach U tso P base (flushCfg c u e L) (flushCfg d u e L') :=
  Silmaril.Proofs.Process.Mt.Reorder.reach_flush_comm hE hS hF hR hb h

section
variable {A : MtCfg U.St γ sc.S} {u : Nat} {r : TRec U.St} {s s' : U.St} {es : List Event}
  {m : Memory}

/-- A buffered plain step from an SC configuration's image reaches the fresh configuration. -/
theorem fresh_step (hE : EvLocal U) (hl : A.Live U) (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false) :
    MtStep U tso P base A.toTso (freshCfg A u r s' (writesOf es m)) :=
  Silmaril.Proofs.Process.Mt.Reorder.fresh_step hE hl ht hr hs hbar

/-- **A hit right after a fresh step is an SC race.** -/
theorem race_of_fresh_hit (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false)
    {e : BufEntry} (he : e ∈ writesOf es m)
    (hh : Hit U P (freshCfg A u r s' (writesOf es m)) u e) : Race U P A :=
  Silmaril.Proofs.Process.Mt.Reorder.race_of_fresh_hit ht hr hs hbar he hh

/-- **The first flush of a fresh step moves before the next step** in a race-free process. -/
theorem fresh_flush_comm (hE : EvLocal U) (hS : SyncLocal U P) (hF : PrimFp P)
    (hR : PrimRead P) {C0 : MtCfg U.St γ sc.S} (hRF : RaceFree U P base C0)
    (hA : MtReach U sc P base C0 A) (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : U.step u s A.ms A.g (.step s' (some es) m)) (hbar : barrier es = false)
    {e : BufEntry} {W : List BufEntry} (hW : writesOf es m = e :: W)
    {c₂ : MtCfg U.St γ tso.S} (h2 : MtStep U tso P base (freshCfg A u r s' (writesOf es m)) c₂)
    (hnf : ¬ IsFlush (freshCfg A u r s' (writesOf es m)) c₂) :
    ∃ L', c₂.ms.buf u = e :: L' ∧
      MtStep U tso P base (flushCfg (freshCfg A u r s' (writesOf es m)) u e W)
        (flushCfg c₂ u e L') :=
  Silmaril.Proofs.Process.Mt.Reorder.fresh_flush_comm hE hS hF hR hRF hA ht hr hs hbar hW h2 hnf

/-- **A single-store fresh step, flushed at once, is the SC step.** -/
theorem fresh_single_sc (hE : EvLocal U) (hl : A.Live U) (ht : A.th u = some r)
    (hr : r.st = .run s) (hs : U.step u s A.ms A.g (.step s' (some es) m)) {e : BufEntry}
    (h1 : writesOf es m = [e]) :
    MtStep U sc P base A { A with th := setTh A.th u { r with st := .run s' }, ms := m } ∧
      flushCfg (freshCfg A u r s' (writesOf es m)) u e [] =
        MtCfg.toTso { A with th := setTh A.th u { r with st := .run s' }, ms := m } :=
  Silmaril.Proofs.Process.Mt.Reorder.fresh_single_sc hE hl ht hr hs h1

end

end Silmaril.Process.Mt.Reorder

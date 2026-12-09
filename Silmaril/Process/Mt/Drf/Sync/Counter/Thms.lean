module

public import Silmaril.Process.Mt.Drf.Sync.Counter.Defs
import Silmaril.Proofs.Process.Mt.Drf.Sync.Counter

/-!
# Countermodels to `Task.drfSc`, `Task.drfScSync` and `Task.drfScPrim`: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/Drf/Sync/Counter.lean`), for
both variants `v` of the store-buffering process of `Drf/Sync/Counter/Defs`:

* `cx_evLocal`: plain steps have exact access lists (`EvLocal`);
* `cx_raceFree`: the process is race-free under SC (`RaceFree`);
* **`cx_tso`**: a TSO run from the start ends, with every buffer drained, with thread `1` at
  pc `2` and thread `2` at pc `1`;
* **`cx_not_sc`**: no SC run reaches such a configuration;
* **`not_drfSc`**: `Drf/Proc`'s `Task.drfSc` is false;
* `drfSc_needs_syncLocal`: the `fetch` variant has honest primitive footprints (`PrimFp`) and
  is still a counterexample; it fails `SyncLocal` (`cxFetch_not_syncLocal`);
* `drfSc_needs_primFp`: the `fp` variant has local synchronising control (`SyncLocal`) and is
  still a counterexample; it fails `PrimFp` (`cxFp_not_primFp`).

So `Drf/Sync`'s corrected `Task.drfScSync` drops neither premise. It is still false, and
two further premises are needed (`Drf/Sync`'s `Task.drfScPrim`). For the torn process `tx`
and the ghost process `gx` of `Drf/Sync/Counter/Defs`:

* `tx_evLocal`, `tx_syncLocal`, `tx_primFp`, `tx_raceFree` and the same for `gx`: both meet
  every premise of `Task.drfScSync`;
* **`tx_counter`**: a TSO run of `tx` ends, drained, with thread `2` past a call that saw
  thread `1`'s two-store step half flushed; no SC run reaches it (`tx_not_sc`);
* **`gx_counter`**: a TSO run of `gx` ends, drained, with both threads missing the other's
  write (through the ghost); no SC run reaches it (`gx_not_sc`);
* **`not_drfScSync`**: `Task.drfScSync` is false;
* `drfScSync_needs_primRead`: `tx` keeps the ghost (`PrimGhost`) and its plain steps ignore it
  (`GhostFree`); its primitive reads outside its footprint (`tx_not_primRead`);
* `drfScSync_needs_primGhost`: `gx`'s primitive reads only its footprint (`PrimRead`); it sets
  the ghost (`gx_not_primGhost`), which a plain step reads (`gx_not_ghostFree`).

`Task.drfScPrim` is false too. For the torn plain-read process `ty`:

* `ty_evLocal`, `ty_syncLocal`, `ty_primFp`, `ty_primRead`, `ty_primGhost`, `ty_ghostFree`,
  `ty_raceFree`: it meets every premise of `Task.drfScPrim` (and `GhostFree`);
* **`ty_counter`**: a TSO run of `ty` ends, drained, with thread `2` past a plain step that saw
  thread `1`'s two-store step half flushed; no SC run reaches it (`ty_not_sc`);
* **`not_drfScPrim`**: `Task.drfScPrim` is false (`drfScPrim_counter` bundles the premises).
-/

@[expose] public section

namespace Silmaril.Process.Mt.Sync.Counter

open Silmaril.Process.Mt

theorem cx_evLocal (v : Bool) : EvLocal (cx v) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_evLocal v

theorem cx_raceFree (v : Bool) : RaceFree (cx v) (cxP v) (Base.none Unit) cxC0 :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_raceFree v

/-- **A drained TSO endpoint** in which each thread missed the other's write. -/
theorem cx_tso (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (1 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_tso v

/-- **No SC run** has both threads miss the other's write. -/
theorem cx_not_sc (v : Bool) : ¬ ∃ C, MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (1 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cx_not_sc v

theorem cxFetch_primFp : PrimFp (cxP false) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFetch_primFp

theorem cxFetch_not_syncLocal : ¬ SyncLocal (cx false) (cxP false) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFetch_not_syncLocal

theorem cxFp_syncLocal : SyncLocal (cx true) (cxP true) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFp_syncLocal

theorem cxFp_not_primFp : ¬ PrimFp (cxP true) :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.cxFp_not_primFp

/-- Variant `v` is a counterexample to the conclusion of `Task.drfSc`. -/
theorem cx_counter (v : Bool) : ∃ c, MtReach (cx v) tso (cxP v) (Base.none Unit) cxC0.toTso c ∧
    c.Drained ∧ ¬ MtReach (cx v) sc (cxP v) (Base.none Unit) cxC0 c.ofTso :=
  let ⟨c, hc, hd, h1, h2⟩ := cx_tso v; ⟨c, hc, hd, fun h => cx_not_sc v ⟨_, h, h1, h2⟩⟩

/-- **`Task.drfSc` is false.** -/
theorem not_drfSc : ¬ Task.drfSc := fun h =>
  let ⟨c, hc, hd, hn⟩ := cx_counter false
  hn (h (cx false) (cxP false) (Base.none Unit) cxC0 c (cx_evLocal false) (cx_raceFree false) hc hd)

/-- **Honest primitive footprints do not repair `Task.drfSc`**: without `SyncLocal`, an
`EvLocal`, `PrimFp`, race-free process has a drained TSO endpoint SC does not reach. -/
theorem drfSc_needs_syncLocal : EvLocal (cx false) ∧ PrimFp (cxP false) ∧
    RaceFree (cx false) (cxP false) (Base.none Unit) cxC0 ∧
    ∃ c, MtReach (cx false) tso (cxP false) (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach (cx false) sc (cxP false) (Base.none Unit) cxC0 c.ofTso :=
  ⟨cx_evLocal false, cxFetch_primFp, cx_raceFree false, cx_counter false⟩

/-- **Local synchronising control does not repair `Task.drfSc`**: without `PrimFp`, an
`EvLocal`, `SyncLocal`, race-free process has a drained TSO endpoint SC does not reach. -/
theorem drfSc_needs_primFp : EvLocal (cx true) ∧ SyncLocal (cx true) (cxP true) ∧
    RaceFree (cx true) (cxP true) (Base.none Unit) cxC0 ∧
    ∃ c, MtReach (cx true) tso (cxP true) (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach (cx true) sc (cxP true) (Base.none Unit) cxC0 c.ofTso :=
  ⟨cx_evLocal true, cxFp_syncLocal, cx_raceFree true, cx_counter true⟩

/-! ## The torn process -/

theorem tx_evLocal : EvLocal tx := Silmaril.Proofs.Process.Mt.Sync.Counter.tx_evLocal

theorem tx_syncLocal : SyncLocal tx txP := Silmaril.Proofs.Process.Mt.Sync.Counter.tx_syncLocal

theorem tx_primFp : PrimFp txP := Silmaril.Proofs.Process.Mt.Sync.Counter.tx_primFp

theorem tx_primGhost : PrimGhost txP := Silmaril.Proofs.Process.Mt.Sync.Counter.tx_primGhost

theorem tx_ghostFree : GhostFree tx := Silmaril.Proofs.Process.Mt.Sync.Counter.tx_ghostFree

theorem tx_not_primRead : ¬ PrimRead txP :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.tx_not_primRead

theorem tx_raceFree : RaceFree tx txP (Base.none Unit) cxC0 :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.tx_raceFree

/-- **A drained TSO endpoint** in which thread `2`'s call saw thread `1`'s step half done. -/
theorem tx_tso : ∃ c, MtReach tx tso txP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    c.th 1 = some { st := .run (1 : Nat) } ∧ c.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.tx_tso

/-- **No SC run** has thread `2`'s call see the step half done. -/
theorem tx_not_sc : ¬ ∃ C, MtReach tx sc txP (Base.none Unit) cxC0 C ∧
    C.th 1 = some { st := .run (1 : Nat) } ∧ C.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.tx_not_sc

theorem tx_counter : ∃ c, MtReach tx tso txP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    ¬ MtReach tx sc txP (Base.none Unit) cxC0 c.ofTso :=
  let ⟨c, hc, hd, h1, h2⟩ := tx_tso; ⟨c, hc, hd, fun h => tx_not_sc ⟨_, h, h1, h2⟩⟩

/-- **`Task.drfScSync` is false.** -/
theorem not_drfScSync : ¬ Task.drfScSync := fun h =>
  let ⟨c, hc, hd, hn⟩ := tx_counter
  hn (h tx txP (Base.none Unit) cxC0 c tx_evLocal tx_syncLocal tx_primFp tx_raceFree hc hd)

/-- **Primitive outcomes must read only their footprints**: an `EvLocal`, `SyncLocal`, `PrimFp`,
`PrimGhost`, `GhostFree`, race-free process has a drained TSO endpoint SC does not reach; its
primitive reads outside its footprint. -/
theorem drfScSync_needs_primRead : EvLocal tx ∧ SyncLocal tx txP ∧ PrimFp txP ∧
    PrimGhost txP ∧ GhostFree tx ∧ ¬ PrimRead txP ∧ RaceFree tx txP (Base.none Unit) cxC0 ∧
    ∃ c, MtReach tx tso txP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach tx sc txP (Base.none Unit) cxC0 c.ofTso :=
  ⟨tx_evLocal, tx_syncLocal, tx_primFp, tx_primGhost, tx_ghostFree, tx_not_primRead,
    tx_raceFree, tx_counter⟩

/-! ## The ghost process -/

theorem gx_evLocal : EvLocal gx := Silmaril.Proofs.Process.Mt.Sync.Counter.gx_evLocal

theorem gx_syncLocal : SyncLocal gx gxP := Silmaril.Proofs.Process.Mt.Sync.Counter.gx_syncLocal

theorem gx_primFp : PrimFp gxP := Silmaril.Proofs.Process.Mt.Sync.Counter.gx_primFp

theorem gx_primRead : PrimRead gxP := Silmaril.Proofs.Process.Mt.Sync.Counter.gx_primRead

theorem gx_not_primGhost : ¬ PrimGhost gxP :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.gx_not_primGhost

theorem gx_not_ghostFree : ¬ GhostFree gx :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.gx_not_ghostFree

theorem gx_raceFree : RaceFree gx gxP (Base.none Nat) gxC0 :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.gx_raceFree

/-- **A drained TSO endpoint** in which both threads missed the other's write: thread `1` the
ghost, thread `2` address `10`. -/
theorem gx_tso : ∃ c, MtReach gx tso gxP (Base.none Nat) gxC0.toTso c ∧ c.Drained ∧
    c.th 1 = some { st := .run (2 : Nat) } ∧ c.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.gx_tso

/-- **No SC run** has both threads miss the other's write. -/
theorem gx_not_sc : ¬ ∃ C, MtReach gx sc gxP (Base.none Nat) gxC0 C ∧
    C.th 1 = some { st := .run (2 : Nat) } ∧ C.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.gx_not_sc

theorem gx_counter : ∃ c, MtReach gx tso gxP (Base.none Nat) gxC0.toTso c ∧ c.Drained ∧
    ¬ MtReach gx sc gxP (Base.none Nat) gxC0 c.ofTso :=
  let ⟨c, hc, hd, h1, h2⟩ := gx_tso; ⟨c, hc, hd, fun h => gx_not_sc ⟨_, h, h1, h2⟩⟩

/-- **Primitives must keep the ghost** (or plain steps ignore it): an `EvLocal`, `SyncLocal`,
`PrimFp`, `PrimRead`, race-free process has a drained TSO endpoint SC does not reach; its
primitive sets the ghost, and a plain step reads it. -/
theorem drfScSync_needs_primGhost : EvLocal gx ∧ SyncLocal gx gxP ∧ PrimFp gxP ∧
    PrimRead gxP ∧ ¬ PrimGhost gxP ∧ ¬ GhostFree gx ∧
    RaceFree gx gxP (Base.none Nat) gxC0 ∧
    ∃ c, MtReach gx tso gxP (Base.none Nat) gxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach gx sc gxP (Base.none Nat) gxC0 c.ofTso :=
  ⟨gx_evLocal, gx_syncLocal, gx_primFp, gx_primRead, gx_not_primGhost, gx_not_ghostFree,
    gx_raceFree, gx_counter⟩

/-! ## The torn plain read -/

theorem ty_evLocal : EvLocal ty := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_evLocal

theorem ty_syncLocal : SyncLocal ty tyP := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_syncLocal

theorem ty_primFp : PrimFp tyP := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_primFp

theorem ty_primRead : PrimRead tyP := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_primRead

theorem ty_primGhost : PrimGhost tyP := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_primGhost

theorem ty_ghostFree : GhostFree ty := Silmaril.Proofs.Process.Mt.Sync.Counter.ty_ghostFree

theorem ty_raceFree : RaceFree ty tyP (Base.none Unit) cxC0 :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.ty_raceFree

/-- **A drained TSO endpoint** in which thread `2`'s plain step saw thread `1`'s step half
done. -/
theorem ty_tso : ∃ c, MtReach ty tso tyP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    c.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.ty_tso

/-- **No SC run** moves thread `2`: its only step needs a half-written memory. -/
theorem ty_not_sc : ¬ ∃ C, MtReach ty sc tyP (Base.none Unit) cxC0 C ∧
    C.th 2 = some { st := .run (2 : Nat) } :=
  Silmaril.Proofs.Process.Mt.Sync.Counter.ty_not_sc

theorem ty_counter : ∃ c, MtReach ty tso tyP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
    ¬ MtReach ty sc tyP (Base.none Unit) cxC0 c.ofTso :=
  let ⟨c, hc, hd, h2⟩ := ty_tso; ⟨c, hc, hd, fun h => ty_not_sc ⟨_, h, h2⟩⟩

/-- **`Task.drfScPrim` is false.** -/
theorem not_drfScPrim : ¬ Task.drfScPrim := fun h =>
  let ⟨c, hc, hd, hn⟩ := ty_counter
  hn (h ty tyP (Base.none Unit) cxC0 c ty_evLocal ty_syncLocal ty_primFp ty_primRead
    ty_primGhost ty_raceFree hc hd)

/-- **Every premise of `Task.drfScPrim`, and `GhostFree`, with a drained TSO endpoint SC does
not reach**: no primitive is involved; the conflict is between two plain steps, and the
reading one is offered only on a half-written memory, which no SC-reachable configuration
has. -/
theorem drfScPrim_counter : EvLocal ty ∧ SyncLocal ty tyP ∧ PrimFp tyP ∧ PrimRead tyP ∧
    PrimGhost tyP ∧ GhostFree ty ∧ RaceFree ty tyP (Base.none Unit) cxC0 ∧
    ∃ c, MtReach ty tso tyP (Base.none Unit) cxC0.toTso c ∧ c.Drained ∧
      ¬ MtReach ty sc tyP (Base.none Unit) cxC0 c.ofTso :=
  ⟨ty_evLocal, ty_syncLocal, ty_primFp, ty_primRead, ty_primGhost, ty_ghostFree, ty_raceFree,
    ty_counter⟩

end Silmaril.Process.Mt.Sync.Counter

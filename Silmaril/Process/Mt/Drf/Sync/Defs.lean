module

public import Silmaril.Process.Mt.Drf.Proc.Defs

/-!
# DRF-SC for the process model: corrected statements

`Drf/Proc`'s `Task.drfSc` is **false** (`Drf/Sync/Counter`: `not_drfSc`). Its race notion
`Race` charges an action only with the bytes it declares (`UOut.Touches`), but nothing ties
what a thread does next to those bytes except for plain steps (`EvLocal`). Two hidden channels
break DRF-SC, each with a two-thread store-buffering countermodel:

* **synchronising control** (`SyncLocal`): whether a thread's next action is a system call,
  a primitive call or a fault, and with which arguments and continuation, may depend on bytes
  the action does not touch (on x86: the instruction fetch of a `syscall`, or of a `call` to a
  primitive). A thread then sees a byte another thread has buffered without racing on it;
* **primitive footprints** (`PrimFp`): `Race` measures a primitive call by its declared
  footprint `PrimSpec.fp` (for thread id `0`), which `MtStep` does not enforce; a
  specification that writes outside it (`PrimSpec.FpOk` fails) hides the write.

`Task.drfScSync` adds exactly these two premises. **It is false too** (`Drf/Sync/Counter`:
`not_drfScSync`), through two further channels, each with a countermodel that meets every
premise of `Task.drfScSync` and the other new premise:

* **primitive results** (`PrimRead`): `PrimSpec.FpOk` bounds what a primitive *writes* and
  what its *precondition* reads, but not what its *outcome* reads. A primitive with an empty
  footprint can then read bytes another thread's plain step wrote, invisibly to `Race`. One
  plain step with two store events leaves two store-buffer entries under `tso`, flushed one
  at a time, so such a read can see the step half done, which no SC run shows
  (`tx_counter`);
* **the library ghost** (`PrimGhost`): plain steps may read the ghost (`EvLocal` fixes it),
  and a primitive with an empty footprint may write it, so the ghost is a shared location
  `Race` does not see. Store buffering through it, with the store guarded by the ghost so
  that nothing races, is a TSO outcome SC does not have (`gx_counter`). Plain steps that
  ignore the ghost (`GhostFree`) would close this channel as well.

`Task.drfScPrim` adds `PrimRead` and `PrimGhost` (every standard primitive keeps the ghost:
`Drf/Sync/Thms`: `table_primGhost`; that they read only their footprints is expected but not
proved here). The countermodels show none of its four premises beyond `EvLocal` can be dropped
(`drfSc_needs_syncLocal`, `drfSc_needs_primFp`, `drfScSync_needs_primRead`,
`drfScSync_needs_primGhost`). **It is false too** (`Drf/Sync/Counter`: `not_drfScPrim`),
through a channel that involves no primitive:

* **half-flushed plain reads**: one plain step with two store events leaves two store-buffer
  entries, so between the two flushes the shared memory has the step half done, a memory no
  SC-reachable configuration need have. `EvLocal` lets a plain step of another thread be
  offered only on such a memory (its access list reads both bytes, and its outcome is a
  function of them); it conflicts with the store step, but `Race` asks for both actions to be
  offered in one SC-reachable configuration, and the reading one never is (`ty`). The premises
  bound what an action reads, not *when it is offered*.

## The intended proof, and where it breaks

A first-race reordering of the TSO run, for drained endpoints only (not stepwise reflection,
faults or progress). For a TSO configuration `c` reached from `C0.toTso`, the SC witness `A`
(reached from `C0`) **lags** `c`: each thread `u` with pending entries has a **pending block**,
the buffered plain steps it issued after its last step with a flushed entry. `A` has executed
every other step of the run in TSO order, a step with entries when its first entry was
flushed, so `A` has `u` at the start of its block. The invariant relating `c` and `A`:

* outside pending blocks, `A.th = c.th`, and `A` has the same primitive state, ghost, mode bit
  and status as `c`;
* `A.ms` is `c.ms.mem` (same mapping list) with the not-yet-flushed entries of each thread's
  partially flushed step installed; the pending entries of one thread are kept in order
  (FIFO: `writesOf` in event order, appended per step, flushed from the head);
* each pending block **replays** from `A`: run in SC on `A.ms` plus the thread's own earlier
  block writes, its steps are enabled, reach `c.th u`, and produce exactly `c.ms.buf u`.
  This uses `EvLocal` (the replay sees the same bytes on each step's read set) and that no
  step `A` has executed since the block started wrote those bytes.

A TSO step of thread `v` that touches no byte written by a pending block, and writes no byte
read by one, is mirrored by the same step from `A` (`EvLocal`, `SyncLocal`, `PrimFp`,
`PrimRead`); the
first one that does not is the race. `Drf/Reorder` proves the commutation this rests on
(`step_flush_comm`, for every arm of `MtStep`) and the first case (`race_of_fresh_hit`,
`fresh_flush_comm`, `fresh_single_sc`). Running `u`'s block from `A` up to its first step that
conflicts with `v`'s action gives an SC-reachable configuration in which **both** actions are
offered: `u`'s by replay, `v`'s because the replayed prefix writes nothing `v`'s action
touches (`EvLocal`, `SyncLocal`; a library step touches every byte, so then the prefix is
empty). A partially flushed step is executed in `A` with its remaining entries installed; a
step of another thread reading those bytes must touch them (`PrimRead` for primitives), but
it need not be offered on `A`'s memory, so it need not race with the step: **this is the step
that fails** (`ty`). A buffered step that reads the ghost replays after other threads' steps
because only library and `base` steps, which touch every byte, change the ghost
(`PrimGhost`). A step that ends the process forces every pending block to run before it in
`A`; it is a kernel step, which reads no byte outside `UOut.Touches`, or a library or `base`
step, which touches every byte (`PrimGhost` keeps primitives from ending it), so a pending
block it would see differently races with it. `Drf/Own/Dyn/Thms` has the flush commutation
lemmas this argument rearranges runs with.
-/

@[expose] public section

namespace Silmaril.Process.Mt

open Silmaril.X86.MemEvent (Agree)

variable {γ : Type}

/-- Outcomes that carry no memory and run synchronised: system calls, primitive calls, faults. -/
def UOut.Call {σ : Type} : UOut σ γ → Prop
  | .sys .. | .prim .. | .stop => True
  | _ => False

/-- **Synchronising control is local**: a system call, primitive call or fault that thread `t`
(record `r`) may perform from memory `m` it may also perform, with the same arguments and
continuations, from any memory that agrees with `m` on the bytes the action touches
(`UOut.Touches`) and has the same mapping list. Plain steps are `EvLocal`'s; library steps and
plain steps without an access list touch every byte, so the condition is vacuous for them. -/
def SyncLocal (U : UIsa γ) (P : PrimTable γ) : Prop :=
  ∀ t (r : TRec U.St) s m g (o : UOut U.St γ), U.step t s m g o → o.Call →
    ∀ n, Agree (o.Touches P r) m n → U.step t s n g o

/-- **Primitive footprints are honest**: every primitive respects its footprint
(`PrimSpec.FpOk`), and the footprint does not depend on the calling thread (`Race` measures it
for thread id `0`). -/
def PrimFp (P : PrimTable γ) : Prop :=
  ∀ p sp, P p = some sp → sp.FpOk ∧ ∀ t args a, sp.fp t args a ↔ sp.fp 0 args a

/-- **DRF-SC with local synchronising control and honest footprints: false**
(`Drf/Sync/Counter`: `not_drfScSync`). `Task.drfScPrim` adds the missing premises. -/
def Task.drfScSync : Prop :=
  ∀ {γ : Type} (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (C0 : MtCfg U.St γ sc.S)
    (C : MtCfg U.St γ tso.S),
    EvLocal U → SyncLocal U P → PrimFp P → RaceFree U P base C0 →
      MtReach U tso P base C0.toTso C → C.Drained → MtReach U sc P base C0 C.ofTso

/-- **Plain steps ignore the library ghost**: a buffered plain step thread `t` may take with
ghost `g` it may take with any ghost. `X86.mtX` should have this shape (its plain steps come
from `Str9FsXN`, which does not see the ghost; not proved here). Not a premise of
`Task.drfScPrim`; against the ghost countermodel it would do instead of `PrimGhost`. -/
def GhostFree (U : UIsa γ) : Prop :=
  ∀ t s m g g' (o : UOut U.St γ), U.step t s m g o → o.Buffered → U.step t s m g' o

/-- **Primitive outcomes read only the footprint**: from a shared state that differs only in
bytes outside the footprint (same mapping list, primitive state, ghost and mode bit), a
primitive has an outcome with the same result, primitive state and ghost, and the same bytes
on the footprint. (Outside the footprint `PrimSpec.FpOk` keeps every byte.) -/
def PrimRead (P : PrimTable γ) : Prop :=
  ∀ p sp, P p = some sp → ∀ t args (sh sh' : Sh γ) ret sh2, sh'.ps = sh.ps →
    sh'.g = sh.g → sh'.mt = sh.mt → sh'.mem.regions = sh.mem.regions →
    (∀ a, sp.fp t args a → sh'.mem.bytes[a]? = sh.mem.bytes[a]?) →
    sp.post t args sh ret sh2 →
      ∃ sh2', sp.post t args sh' ret sh2' ∧ sh2'.ps = sh2.ps ∧ sh2'.g = sh2.g ∧
        ∀ a, sp.fp t args a → sh2'.mem.bytes[a]? = sh2.mem.bytes[a]?

/-- **Primitives keep the library ghost**: no outcome of a primitive changes `Sh.g`. Every
standard primitive satisfies it (`Drf/Sync/Thms`: `table_primGhost`). -/
def PrimGhost (P : PrimTable γ) : Prop :=
  ∀ p sp, P p = some sp → ∀ t args sh ret (sh2 : Sh γ), sp.post t args sh ret sh2 →
    sh2.g = sh.g

/-- **DRF-SC for the process model, corrected again: false** (`Drf/Sync/Counter`:
`not_drfScPrim`). `Task.drfScSync` with primitive outcomes that read only their footprints
and keep the library ghost. -/
def Task.drfScPrim : Prop :=
  ∀ {γ : Type} (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (C0 : MtCfg U.St γ sc.S)
    (C : MtCfg U.St γ tso.S),
    EvLocal U → SyncLocal U P → PrimFp P → PrimRead P → PrimGhost P →
      RaceFree U P base C0 → MtReach U tso P base C0.toTso C → C.Drained →
        MtReach U sc P base C0 C.ofTso

end Silmaril.Process.Mt

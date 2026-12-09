module

public import Silmaril.Process.Mt.X86.Acc.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Process.Mt.Drf.Proc.Defs
import Silmaril.Proofs.Process.Mt.X86.Acc
import Silmaril.Proofs.Process.Mt.X86.Acc.Local

/-!
# The x86 access lists: the SC→TSO obligation, and exactness with the fetch

`Refine/Thms.tso_safe_sc` pulls safety of the TSO process back to the SC process for an ISA
`U` with `U.PlainOk ScOk`: every plain step keeps the mapping list and, for a known access list
that is neither locked nor fencing, replaying its write set onto the memory before the step
gives the memory after it. This file proves that obligation for the concrete multithreaded
x86-64 ISA `mtX` (proofs in `Silmaril/Proofs/Process/Mt/X86/Acc.lean`).

* `step_acc`: for **every** instruction `Str9FsXN.step` executes (all of its fetch chain:
  `Ext`/`Ext8`, `Ext9`, the string forms, the `Str9Fs` atomic and FS forms, `Sse9`,
  `rep stosd`, `Narrow9`), the extractor `accOf` gives an access list, the step changed bytes
  only in its write set and kept the mapping list (`Memory.WritesWithin`), and replaying the
  write set with the bytes after the step gives the memory after the step. The replay is an
  equation of `Memory`s, by extensionality of `Memory.bytes` (an `ExtHashMap`).
* `acc_isSome`: the extractor is total on decoded instructions (the coverage half of
  `Drf/Proc`'s `Task.x86Acc`).
* `plainOk_of_instr`: **the dispatcher reduction**. Of `mtX`'s outcomes only two are plain
  steps: the thread-local `arch_prctl (ARCH_SET_FS)` (no access list, memory unchanged) and a
  `Str9FsXN` instruction with access list `X.acc c m`. Primitive calls, library steps, other
  system calls and `stop` (undecoded instructions and architectural faults, unchanged) are not
  plain steps, and `PlainOk` asks nothing of them.
* `plainOk_scOk`: `(mtX X.withAcc).PlainOk ScOk`, for every environment `X` (primitives,
  library contracts, ended predicate arbitrary). `plainOk_scOk_none`: the same for an
  environment with no access lists (`mtX`'s default).
* **`tso_safe_sc_x86`**: `tso_safe_sc` for `mtX X.withAcc`, with no hypothesis left on the ISA.
* Locked accesses: `atomic_locked` (each event of an atomic form carries `Atomic9.tag`'s
  `locked` bit), `atomic_barrier` (so a locked form with a memory event is a barrier: `tso`
  runs it on a drained buffer; fences are `fence` events, barriers by definition).
  `ext8_not_barrier`: every `Ext`/`Ext8` instruction is a plain unlocked access list, so `tso`
  buffers its writes (the extractor does not make everything a barrier).

**Exact access lists: the fetch-aware extractor** (proofs in
`Silmaril/Proofs/Process/Mt/X86/Acc/Local.lean`).
* `step_rel`: if `accOf c m = some es` and `n` has `m`'s mapping list and `m`'s bytes on the
  read set of `fetchEv rip :: es` (the 15-byte code window and the data loads), then
  `accOf c n = some es` (same instruction, same list) and the two `Str9FsXN` steps both fail or
  end in the same core and XMM file with memories patched on exactly the write set of `es`
  (`Patched`: mapping lists kept, the same bytes written, every written byte write-permitted
  before and backed after, nothing else changed). Faults are replayed too.
* **`evLocal_accOfF`**: `EvLocal (mtX { X with acc := accOfF })` for every environment `X`:
  `mtX`'s whole dispatcher (primitive and library entry points do not depend on memory; the
  `syscall` test reads two bytes of the code window) replays a plain step with the same thread
  outcome and the same access list.
* **`x86Acc : Task.x86Acc`**: `Drf/Proc`'s task, with `accOfF` as the witness.
* `plainOk_scOk_fetch`, `tso_safe_sc_x86_fetch`: the fetch-aware environment `X.withAccF`
  still meets `ScOk` (the fetch is a load), so the SC→TSO refinement applies to the same
  environment for which `EvLocal` holds. `barrier_fetch_cons`: the fetch does not make a step a
  barrier.

**Not claimed.** `accOf` without the fetch is not claimed `EvLocal` (nor expected to be:
which instruction runs depends on the code bytes, outside its read set). The fetch event over-
approximates the bytes the decoder consumes by the whole 15-byte window, which is what the model
reads; so a write to a byte up to 14 bytes past the end of an instruction counts as a conflict
with its fetch in `Drf/Proc`'s `Race`. Reflection along `scTso` (DRF-SC, `Task.drfSc`) and the
many-thread to one-thread functor are separate.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86.MemEvent (Event writeSet)

variable {γ : Type}

/-- **Every executed instruction has an extracted access list whose write set is exact**:
the step kept the mapping list, changed bytes only in the write set, and replaying the write
set onto the memory before the step gives the memory after it. -/
theorem step_acc {c : Core} {m : Memory} {y : Silmaril.X86.Sse9.XState}
    (h : Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y) :
    ∃ es, accOf c m = some es ∧ Memory.WritesWithin m y.m.memory (writeSet es) ∧
      overlay m (writesOf es y.m.memory) = y.m.memory :=
  Silmaril.Proofs.Process.Mt.X86.Acc.step_acc_ww h

/-- The extractor gives an access list for every instruction `Str9FsXN` executes. -/
theorem acc_isSome {c : Core} {m : Memory}
    (h : (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩).isSome) : (accOf c m).isSome :=
  Silmaril.Proofs.Process.Mt.X86.Acc.acc_isSome h

/-- **The dispatcher reduction**: a side condition holds of every plain step of `mtX X` once it
holds of the `arch_prctl` step (memory unchanged, no access list) and of every `Str9FsXN`
instruction with its access list `X.acc c m`. -/
theorem plainOk_of_instr {Ok : PlainCond} (X : Env γ) (hsys : ∀ t m, Ok t none m m)
    (hins : ∀ t (c : Core) m y, Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩ = some y →
      Ok t (X.acc c m) m y.m.memory) :
    UIsa.PlainOk Ok (mtX X) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_of_instr X hsys hins

/-- **The concrete x86 ISA, with the extracted access lists, meets `ScOk`.** -/
theorem plainOk_scOk (X : Env γ) : UIsa.PlainOk ScOk (mtX X.withAcc) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_scOk X

/-- With no access lists (every instruction a barrier), `mtX` meets `ScOk` too. -/
theorem plainOk_scOk_none (X : Env γ) (hX : X.acc = fun _ _ => none) :
    UIsa.PlainOk ScOk (mtX X) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_scOk_none X hX

/-- **Safety of the multithreaded x86 process under x86-TSO pulls back to SC**: if no
configuration the TSO process reaches from `C0` (empty store buffers) faults, then no
configuration the SC process reaches from `C0` faults. `tso_safe_sc` with `plainOk_scOk`. -/
theorem tso_safe_sc_x86 (X : Env γ) {P : PrimTable γ} {base : Base γ}
    {C0 : MtCfg (mtX X.withAcc).St γ sc.S}
    (hsafe : ∀ D, MtReach (mtX X.withAcc) tso P base { C0 with ms := ⟨C0.ms, fun _ => []⟩ } D →
      ¬ MtFault (mtX X.withAcc) tso P D)
    {C : MtCfg (mtX X.withAcc).St γ sc.S} (hr : MtReach (mtX X.withAcc) sc P base C0 C) :
    ¬ MtFault (mtX X.withAcc) sc P C :=
  tso_safe_sc (plainOk_scOk X) hsafe hr

/-- Each event of an atomic form carries the form's `locked` tag. -/
theorem atomic_locked (i : Silmaril.X86.Atomic9.New) (s : Silmaril.X86.State)
    (next : Silmaril.X86.Word) :
    ∀ e ∈ Silmaril.X86.MemEvent.atomic9NewAccesses i s next,
      e.locked = (Silmaril.X86.Atomic9.tag i).locked :=
  Silmaril.Proofs.Process.Mt.X86.Acc.atomic_locked i s next

/-- **A locked atomic form is a barrier** (`tso` runs it on a drained buffer). -/
theorem atomic_barrier (i : Silmaril.X86.Atomic9.New) (s : Silmaril.X86.State)
    (next : Silmaril.X86.Word) (hl : (Silmaril.X86.Atomic9.tag i).locked = true)
    (hne : Silmaril.X86.MemEvent.atomic9NewAccesses i s next ≠ []) :
    barrier (Silmaril.X86.MemEvent.atomic9NewAccesses i s next) = true :=
  Silmaril.Proofs.Process.Mt.X86.Acc.atomic_barrier i s next hl hne

/-- **Plain instructions are buffered**: every `Ext`/`Ext8` access list is unlocked and has no
fence. -/
theorem ext8_not_barrier (i : Silmaril.X86.Ext8.Instr) (s : Silmaril.X86.State) (n : Nat) :
    barrier (Silmaril.X86.MemEvent.ext8Accesses i s n) = false :=
  Silmaril.Proofs.Process.Mt.X86.Acc.ext8_not_barrier i s n

/-! ## Exact access lists with the fetch -/

open Silmaril.X86.MemEvent (Agree readSet fetchEv)

/-- **Replay of one `Str9FsXN` step** on a memory that agrees on the mapping list, the code
window and the data read set: the same access list, and both steps fail or end in the same
core and XMM file with memories patched on exactly the write set. -/
theorem step_rel {c : Core} {m n : Memory} {es : List Event} (he : accOf c m = some es)
    (hA : Agree (readSet (fetchEv c.core.rip.toNat :: es)) m n) :
    accOf c n = some es ∧
      StepRel (writeSet es) m n
        (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, m⟩, c.xmm⟩)
        (Silmaril.X86.Str9FsXN.step ⟨⟨c.core, n⟩, c.xmm⟩) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.step_rel he hA

/-- **The fetch-aware access lists are exact** (`EvLocal`), for every environment. -/
theorem evLocal_accOfF (X : Env γ) : EvLocal (mtX { X with acc := accOfF }) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.evLocal_accOfF X

/-- **`Task.x86Acc` holds**: `accOfF` is an exact access-list extractor for `Str9FsXN`,
defined on every instruction it executes. -/
theorem x86Acc : Task.x86Acc (γ := γ) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.x86Acc

/-- The fetch-aware environment meets `ScOk`. -/
theorem plainOk_scOk_fetch (X : Env γ) : UIsa.PlainOk ScOk (mtX X.withAccF) :=
  Silmaril.Proofs.Process.Mt.X86.Acc.plainOk_scOk_fetch X

/-- `tso_safe_sc` for the fetch-aware environment. -/
theorem tso_safe_sc_x86_fetch (X : Env γ) {P : PrimTable γ} {base : Base γ}
    {C0 : MtCfg (mtX X.withAccF).St γ sc.S}
    (hsafe : ∀ D, MtReach (mtX X.withAccF) tso P base { C0 with ms := ⟨C0.ms, fun _ => []⟩ } D →
      ¬ MtFault (mtX X.withAccF) tso P D)
    {C : MtCfg (mtX X.withAccF).St γ sc.S} (hr : MtReach (mtX X.withAccF) sc P base C0 C) :
    ¬ MtFault (mtX X.withAccF) sc P C :=
  tso_safe_sc (plainOk_scOk_fetch X) hsafe hr

/-- The fetch event is neither locked nor a fence: it does not make a step a barrier. -/
theorem barrier_fetch_cons (a : Nat) (es : List Event) :
    barrier (fetchEv a :: es) = barrier es :=
  Silmaril.Proofs.Process.Mt.X86.Acc.barrier_fetch_cons a es

end Silmaril.Process.Mt.X86

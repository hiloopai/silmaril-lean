module

public import Silmaril.Process.Mt.X86.Entries.Defs
public import Silmaril.Process.Mt.X86.Acc.Thms
public import Silmaril.Process.Mt.Drf.Reorder.Single.Thms
import Silmaril.Proofs.Process.Mt.X86.Entries

/-!
# Store-buffer entries of x86 steps: results

PROVED (standard axioms; proofs in `Silmaril/Proofs/Process/Mt/X86/Entries.lean`).

## Which steps enqueue how many entries

The answer is about `mtX X.withAccF`, the fetch-aware x86 process of `Mt/X86/Acc`, for every
environment `X` (primitive and library entry points and `ended` are arbitrary).

* **`count_accOfF`**: every list the extractor gives has at most one store event. Every list
  also reads the byte at `rip`: the fetch window is a load, so the step touches some byte.
  This covers the whole fetch chain of `Str9FsXN`:
  * `Ext`/`Ext8`, `Ext9`;
  * the string forms (`movsb`, one element of `rep movsq`/`rep stosq`) and `rep stosd`;
  * the `Str9Fs` atomic and FS forms, `Sse9` and `Narrow9`.

  It is proved branch by branch from the `MemEvent` list definitions, so it holds whichever
  instruction the code bytes decode to: **data-dependent decoding does not matter**. The
  forms with both a load and a store (`push r/m`, indirect `call`, `movsb`, an element of
  `rep movsq`) have one store event; `rep` forms with `rcx = 0` have none. A 16-byte SSE
  store is one event, so one entry.
* **`writesOf_length`**: a buffered step enqueues `storeCount es` entries. This counts events,
  not bytes.
* **`step_entries`, `writes_le_one`**: through `mtX`'s whole dispatcher (`plainOk_of_instr`),
  every plain step of `mtX X.withAccF` with an access list enqueues at most one entry. The other
  outcomes enqueue none:
  * `arch_prctl` has no access list, so it is a barrier;
  * a locked or fencing form is a barrier, and `tso` writes it directly;
  * primitive calls, library steps and system calls are synchronising;
  * an undecoded or faulting instruction is `stop`, which takes no step.

## The SC transfer

**`x86_one_sc`**: `Drf/Reorder/Single`'s `one_sc` for `mtX X.withAccF`. Its ISA premise
`EvLocal` is `evLocal_accOfF`. Its single-entry and touch premises are `writes_le_one` and the
fetch. What remains are the hypotheses on the program and its environment:
* honest primitive footprints (`PrimFp P`);
* primitives that keep the ghost (`PrimGhost P`; the standard table has it: `table_primGhost`);
* race freedom from `C0`;
* a run in the one-entry window that is still live when the entry drains.

## Scope of the claim

* **Code bytes are ordinary memory.** Nothing here assumes executable bytes are stable or
  immutable. The fetch window is in every read set, so a write to code that `u`'s step fetches
  is a conflict, and race freedom rules it out. Mapping lists (and so permissions) change only
  in synchronising steps, which run with drained buffers. Separating stable code from data would
  be needed for a `SyncLocal`-type premise for `mtX`. Whether `mtX` takes a `syscall` or a
  `stop` depends on code bytes outside `UOut.Touches`. Such a premise is not stated here.
* **Unsupported instructions and faults**: an instruction `Str9FsXN` does not decode is `stop`,
  a fault with no step; it enqueues nothing. The SC transfer says nothing about faults.
* **Not full x86**: the claim covers the instructions `Str9FsXN` models, and only those.
* **Not hardware atomicity**: an entry is flushed in one silent step of `tso`; see
  `Entries/Defs`.
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.Process (Memory)
open Silmaril.Process.Mt.Reorder
open Silmaril.X86.MemEvent (Event readSet)

variable {γ : Type}

/-- **The extracted access lists have at most one store event**, and read the fetch window. -/
theorem count_accOfF {c : Core} {m : Memory} {es : List Event} (h : accOfF c m = some es) :
    storeCount es ≤ 1 ∧ readSet es c.core.rip.toNat :=
  Silmaril.Proofs.Process.Mt.X86.Entries.count_accOfF h

/-- A buffered step enqueues one entry per store event. -/
theorem writesOf_length (es : List Event) (m : Memory) :
    (writesOf es m).length = storeCount es :=
  Silmaril.Proofs.Process.Mt.X86.Entries.writesOf_length es m

/-- **Every plain x86 step with an access list has at most one store event** and touches a
byte. -/
theorem step_entries (X : Env γ) {t : Nat} {c : Core} {m : Memory} {g : γ} {s' : Core}
    {es : List Event} {m' : Memory}
    (h : (mtX X.withAccF).step t c m g (.step s' (some es) m')) :
    storeCount es ≤ 1 ∧ ∃ a, readSet es a :=
  Silmaril.Proofs.Process.Mt.X86.Entries.step_entries X h

/-- **Every plain x86 step enqueues at most one store-buffer entry.** -/
theorem writes_le_one (X : Env γ) {t : Nat} {c : Core} {m : Memory} {g : γ} {s' : Core}
    {es : List Event} {m' : Memory}
    (h : (mtX X.withAccF).step t c m g (.step s' (some es) m')) :
    (writesOf es m').length ≤ 1 :=
  Silmaril.Proofs.Process.Mt.X86.Entries.writes_le_one X h

/-- **SC transfer for a one-entry x86 window.** `u`'s buffered x86 step from an SC-reachable
`A` stores `e`; it is then the only entry. After a live one-entry window, flushing `e` is a TSO
step to a drained configuration that SC reaches from `C0`. -/
theorem x86_one_sc (X : Env γ) {P : PrimTable γ} {base : Base γ}
    {C0 A : MtCfg Core γ sc.S} {u : Nat} {r : TRec Core} {s s' : Core} {es : List Event}
    {m : Memory} {e : BufEntry} (hF : PrimFp P) (hG : PrimGhost P)
    (hRF : RaceFree (mtX X.withAccF) P base C0) (hA : MtReach (mtX X.withAccF) sc P base C0 A)
    (ht : A.th u = some r) (hr : r.st = .run s)
    (hs : (mtX X.withAccF).step u s A.ms A.g (.step s' (some es) m))
    (hbar : barrier es = false) (he : e ∈ writesOf es m) {c : MtCfg Core γ tso.S}
    (h : Relation.ReflTransGen (OneStep (mtX X.withAccF) P base u e)
      (freshCfg A u r s' (writesOf es m)) c)
    (hl : c.Live (mtX X.withAccF)) :
    writesOf es m = [e] ∧ MtStep (mtX X.withAccF) tso P base c (flushCfg c u e []) ∧
      (flushCfg c u e []).Drained ∧
        MtReach (mtX X.withAccF) sc P base C0 (flushCfg c u e []).ofTso :=
  Silmaril.Proofs.Process.Mt.X86.Entries.x86_one_sc X hF hG hRF hA ht hr hs hbar he h hl

end Silmaril.Process.Mt.X86

module

public import Silmaril.Process.Mt.Drf.Own.Defs

/-!
# DRF transfer with dynamic ownership

`Drf/Own` proves that installing every pending write (`Abs`) is a backward simulation of the
TSO process by the SC process when ownership is **static** (`Disc`). Static ownership forbids
handing a byte from one thread to another, the shape of every lock-protected buffer. This file
lets ownership depend on the SC configuration: `own A t a` says that in the SC configuration
`A`, thread `t` owns byte `a`.

## The fragment (`DDisc`)

The fields of `Disc`, with `own` replaced by `own A` in each SC-reachable `A`, and two
transfer conditions:

* `keep`: across any SC step `A → A'` from a reachable `A`, a running thread whose record the
  step does not change keeps every byte it owns. So a thread loses bytes only at its own steps;
* `plain`: a thread keeps every byte it owns across its own **buffered** plain steps (the
  steps that may leave its buffer nonempty).

So ownership leaves a thread only at its synchronising steps, where under `tso` its buffer is
drained (`MemSys.synced`), as in `Drf.Cert.sync`; it may be taken by any thread at any step.
`Disc.dyn` embeds the static fragment (`fun _ => own`).

## The boundary relation

`DAbs own A c`: `Abs (own A) A c` (the SC configuration `A` is the TSO configuration `c`
with every pending write installed, and each buffered byte is owned, in `A`, by its thread),
and every thread with a nonempty buffer is running (`BufRun`). The second clause is a TSO
invariant: it is what lets `keep` apply to every thread with pending writes (woken waiters,
exited threads and fresh `clone` children have empty buffers).

`Drf/Own/Dyn/Thms` proves `DAbs` is a backward simulation under `DDisc`, with the four
concerns of `Drf/Own` kept apart: drained endpoints are recovered (`drfSc_dyn`), drained
observations transfer (`obs_recover_dyn`), synchronised faults (`SyncFault`) are reflected
(`fault_match_dyn`), and nothing is said about progress.

## Toward reordering

`Drf/Own/Dyn/Thms` also records the structural commutation facts of `tso` that a first-race
reordering argument (`Drf/Reorder`) rearranges runs with: flushing one's own
oldest entry does not change one's view (`view_flushAt_self`); flushing another thread's entry
changes a view only on that entry's bytes (`view_flushAt_other`); flushes of different threads
on disjoint bytes commute (`flushAt_comm`); a flush commutes with another thread's buffered
commit (`append_flushAt_comm`).
-/

@[expose] public section

namespace Silmaril.Process.Mt.Own

open Silmaril.Process.Mt
open Silmaril.X86.MemEvent (Event writeSet)

variable {γ : Type}

/-- The bytes a pending entry covers. -/
def EntCovers (e : BufEntry) (a : Nat) : Prop := e.1 ≤ a ∧ a < e.1 + e.2.length

/-- Flush thread `t`'s oldest pending entry `e` (its buffer `e :: rest`), leaving `rest`: the
state a `tso.silent` step reaches. -/
def flushAt (s : TsoS) (t : Nat) (e : BufEntry) (rest : List BufEntry) : TsoS :=
  ⟨{ s.mem with bytes := Memory.install s.mem.bytes e.1 e.2 }, upd s.buf t rest⟩

/-- Every thread with pending writes is running. -/
def BufRun {σ : Type} (c : MtCfg σ γ tso.S) : Prop :=
  ∀ u, c.ms.buf u ≠ [] → ∃ r s, c.th u = some r ∧ r.st = .run s

/-- **The dynamically owned fragment**: ownership `own A` read off the SC configuration,
exclusive in every reachable configuration, with `Disc`'s frame conditions for `own A`, and
lost by a thread only at its own synchronising steps. -/
structure DDisc (U : UIsa γ) (P : PrimTable γ) (base : Base γ) (C0 : MtCfg U.St γ sc.S)
    (own : MtCfg U.St γ sc.S → Owner) : Prop where
  disj : ∀ A, MtReach U sc P base C0 A → ∀ t u a, own A t a → own A u a → t = u
  /-- A running thread whose record a step leaves alone keeps its bytes. -/
  keep : ∀ A A', MtReach U sc P base C0 A → MtStep U sc P base A A' →
    ∀ u r s, A.th u = some r → r.st = .run s → A'.th u = A.th u → ∀ a, own A u a → own A' u a
  /-- A thread keeps its bytes across its own buffered plain steps. -/
  plain : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ s' es n', U.step t s A.ms A.g (.step s' (some es) n') → barrier es = false →
      ∀ a, own A t a → own { A with th := setTh A.th t { r with st := .run s' }, ms := n' } t a
  plainOk : U.PlainOk ScOk
  wr : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others (own A) t) A.ms m → ∀ s' es m',
      U.step t s m A.g (.step s' (some es) m') → barrier es = false →
        ∀ a, writeSet es a → own A t a
  step : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others (own A) t) A.ms m → ∀ s' es m', U.step t s m A.g (.step s' es m') →
      ∃ n', U.step t s A.ms A.g (.step s' es n') ∧ MemFrame (Others (own A) t) m A.ms m' n'
  lib : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others (own A) t) A.ms m → ∀ s' m' g', U.step t s m A.g (.lib s' m' g') →
      ∃ n', U.step t s A.ms A.g (.lib s' n' g') ∧ MemFrame (Others (own A) t) m A.ms m' n'
  ctl : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ m, AgreeOff (Others (own A) t) A.ms m → ∀ o : UOut U.St γ, UOut.Ctl o →
      U.step t s m A.g o → U.step t s A.ms A.g o
  kern : ∀ A, MtReach U sc P base C0 A → ∀ t r s, A.th t = some r → r.st = .run s →
    ∀ nr args k ch, U.step t s A.ms A.g (.sys nr args k ch) →
      (nr = nrFutex ∨ nr = nrClone ∨ nr = nrExit) →
      ∀ a, (UOut.sys nr args k ch : UOut U.St γ).Touches P r a → ¬ Others (own A) t a
  pre : ∀ A, MtReach U sc P base C0 A → ∀ t p sp, P p = some sp → ∀ args (m : Memory),
    AgreeOff (Others (own A) t) A.ms m →
      (sp.pre t args ⟨m, A.ps, A.g, A.mt⟩ ↔ sp.pre t args (A.sh sc))
  post : ∀ A, MtReach U sc P base C0 A → ∀ t p sp, P p = some sp → ∀ args (m : Memory),
    AgreeOff (Others (own A) t) A.ms m → ∀ ret sh2, sp.post t args ⟨m, A.ps, A.g, A.mt⟩ ret sh2 →
      ∃ sh2' : Sh γ, sp.post t args (A.sh sc) ret sh2' ∧ sh2'.ps = sh2.ps ∧ sh2'.g = sh2.g ∧
        MemFrame (Others (own A) t) m A.ms sh2.mem sh2'.mem
  base : ∀ A, MtReach U sc P base C0 A → ∀ t nr args (m : Memory),
    AgreeOff (Others (own A) t) A.ms m → ∀ ret m' g', base nr t args m A.g ret m' g' →
      ∃ n', base nr t args A.ms A.g ret n' g' ∧ MemFrame (Others (own A) t) m A.ms m' n'

/-- **The boundary relation** with dynamic ownership: `A` is `c` with every pending write
installed, each buffered byte owned in `A` by its thread, and only running threads buffer. -/
def DAbs {σ : Type} (own : MtCfg σ γ sc.S → Owner) (A : MtCfg σ γ sc.S) (c : MtCfg σ γ tso.S) :
    Prop :=
  Abs (own A) A c ∧ BufRun c

end Silmaril.Process.Mt.Own

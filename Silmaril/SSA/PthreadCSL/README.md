# Pthread ownership and handoff

**Neel Krishnaswami** wrote *ssa-v2* and *The concurrent calculus*, including
the fractional lock and thread rules and the shared-slot program used here.
The [pinned port](../../../NOTICES/KrishnaswamiSSA/README.md) is from
`80df7eaef18731316a51ccf036a32b6eb662b033`. The predicates, derived rules,
modified client, process invariants and Sail comparisons below are Silmaril
extensions. They leave the source and its hypotheses unchanged.

## Choose the judgment

| Public import under `Silmaril` | Use it to prove |
| --- | --- |
| [SSA.PthreadCSL.Thms](Thms.lean) | Ownership and lifetime in the source's partial or total concurrent calculus |
| [SSA.PthreadCSL.Clients](Clients.lean) | Total safety and a scheduled exit of a writer and joiner |
| [Process.PthreadCSL.Thms](../../Process/PthreadCSL/Thms.lean) | Direct process CSL obligations for mutex primitives |
| [Process.PthreadCSL.Join](../../Process/PthreadCSL/Join.lean) | Exit, join, result retrieval and a concrete schedule |
| [Machine.PthreadCSL.Thms](../../Machine/PthreadCSL/Thms.lean) | Framed process triples over the actual Sail mutex handler |
| [Process.PthreadCSL.Bridge](../../Process/PthreadCSL/Bridge.lean) | Correspondence of completed calls, error numbers and owner tables |
| [Machine.PthreadCSL.Handoff](../../Machine/PthreadCSL/Handoff.lean) | Legal transfer histories, byte separation and retry visibility |

Each layer has namespace `Silmaril.<region>.PthreadCSL`. SSA is independent
of Machine and Process. The direct process rules also build without either
the SSA port or the Sail models.

## Fractional ownership in λ_lab

See `notes/concurrent/syntax.md` §§3.11–3.12, `lean/SSA/Conc/Thread.lean`,
`Conc/ThreadTot.lean`, `Thread/Tok.lean`, `Std/Assn.lean` and
`Std/ExampleLock.lean` under the same Lean root. The
[concurrent coverage ledger](../../../docs/projects/compilers/ssa-v2/concurrent.md)
separates safety, effects, equations and adequacy.

* `permit x v R` is a positive share of the source lock cell. It allows
  waiting even while another thread holds the mutex. `split` divides a
  share. `compatible` proves agreement of formulas, the fraction bound and
  exclusion of two holders for terms denoting the same name.
  `destroy_exclusive` rules out outstanding shares, including aliases.
* `outside` groups the obligation, permission and private frame. `enter`
  exposes `inside`, with the protected assertion first and `guard` as
  the frame for a heap operation. `guard_wk` transports that frame under
  a result binder. `leave` consumes the payload and held token. Restoring
  the original lockset requires absence of the level before entry.
* Total entry requires `Below`. Total release requires `NoHeld` on the
  deposited resource. `critical` composes both around a continuation
  transformer. `joinDestroy` exchanges a child handle for a complementary
  share, combines the shares and recovers the payload. It checks the join
  order and retains the private frame. All these operational rules use W1.
  The imported [primitive rules](../SeparationInstitution/Concurrent/Rules.lean)
  include creation, fork, detach, standalone join and destruction in both
  modes. Precision and mobility obligations remain at creation and fork.

The [client](Client.lean) uses Krishnaswami's `lockR` and `halfF`.
The worker writes an arbitrary numeral. The parent waits, destroys the lock
and frees the slot. The join transfers resources. It returns no child value
in this calculus. `scheduled_total` uses the source scheduler and
`exits` supplies an exit with any heap as frame. The postcondition concerns
safe cleanup, without asserting a value for the freed slot. The original
parent also reads the slot before joining.

### Proof cost

The two proofs of each client use identical terms and pre/postconditions.
`Concurrent.region_tot` identifies the institutional judgment with
`CValidRegT`. These counts are Lean elaboration heartbeats per declaration
on `nightly-2026-11-05`, identical in three runs with built imports.

| Client | Direct source rules | Bundled institutional rules |
| --- | ---: | ---: |
| Protected write | `writer_direct` 1,932 | `writer_total` 1,718 |
| Join, destroy and free | `retire_direct` 412 | `retire_total` 265 |

Both parent proofs reuse `cleanup_total`. Counts exclude building reusable
lemmas, including `two_halves`. They measure these proofs only. The executed
program is the same in both variants.

## Direct pthread primitives

The [process specification](../../Process/Mt/Pthread/Defs.lean) supplies the
transitions and Linux x86-64 error numbers. `lift` pairs its state with
an independent payload heap and preserves that heap during a primitive.
Use `prim_frame` to retain any disjoint private part, then
[`Csl.atomOk_prims`](../../Process/Mt/Csl/Thms.lean) at call sites.
Whole-program adequacy still requires compatible initial parts and proofs
of the remaining thread steps.

* The mutex store observes one live key twice. The bank always owns one
  observation. When free it also owns the ticket and a payload satisfying
  `L`. `acquire_ok` transfers both on success for NORMAL or ERRORCHECK.
  `unique_ticket` excludes two holders even for an empty payload.
  `release_ok` requires the ticket and a restored payload. It excludes
  undefined unlock and permission failure.
* The thread store observes the child entry and parent's last join result.
  `created` splits a real creation into disjoint parts. `exit_ok` deposits
  a resource satisfying `Q v`. `join_ok` blocks while the child runs and
  transfers the resource on completion. `joined_ok` reads the actual
  value. `join_collect` proves removal, preservation of other entries and
  invalidity of a second join before ID reuse. `join_run` witnesses
  completion for any fresh distinct child and result.

The stores are separate single-object protocols. Ticket cells are logical
observations. The join protocol covers one joinable child and parent.
Integrating multiple objects requires unique identities and a shared store
that respects these observations.

## Sail calls and lock words

`call` uses [Mutex.extra](../../Machine/MemInterface/V2/Sail/Mutex/README.md).
`lock_triple`, `unlock_triple` and `critical_triple` compose with
`Process.Triple.frame`, `.forkJoin` and `.sound`. The resource is abstract
and separate from the backend state. These are partial triples. A blocked
call cannot establish that a critical section terminates.

`checked` adds explicit contract replies. `checked_wait` excludes a
blocking reply under contention by another owner. `exchange`,
`error_preserves` and `checked_triple` track the frame and result.

| Situation | Result |
| --- | --- |
| Occupied trylock | `busy` / EBUSY |
| ERRORCHECK self-lock | `deadlock` / EDEADLK |
| ERRORCHECK invalid unlock | `permission` / EPERM |
| NORMAL self-lock | No successful transition |
| NORMAL invalid unlock | Fault in the process specification, no Sail mutex reply |

`projects` maps every completed nonrecursive primitive at depth at most one
to its SC reply with the entire owner table. `realizes` proves the converse
for ERRORCHECK. This observation keeps an arbitrary external byte heap
fixed. The underlying TSO and RA mutex handlers retain their own drainage
and view conditions.

For the [three-state fragment](../../Machine/MemInterface/V2/Sail/AtomicWord/README.md),
`sc_projects`, `tso_projects` and `ra_projects` project every finite
prefix from start and idle slots to `Mutex.OwnerStep`. TSO starts drained.
The final owner agrees exactly with held control. All bytes outside the
four-byte word are unchanged. The invariant argument extends Silmaril's
existing fragment exclusivity proof to the entire history. `transfer_exchange`
connects each legal transfer to the framed bank equation. `contended`
and `handoff_history` witness an eight-tick SC schedule with three transfers.

Only a successful zero-reading acquisition grants ownership. A failed CAS,
busy exchange, mismatch, registration, wake and either kind of resume
emit no ownership edge. `parking_preserves` shows futex calls leave RA
memory and views alone. `retry_visible` handles release, any finite sequence
of futex calls, a slow-path acquisition reading zero and a load. The payload
must be disjoint and the releaser must have seen its latest timestamps.
The acquire imports the view. For longer abstract mutex histories use
`Mutex.sc_publication`, `tso_publication`, `ra_publication` and
`protected_no_race` with their byte-protection premises.

## Boundaries and references

The projected fragment issues no plain payload operations. Its history
theorem does not simulate the full RA state. The load theorem is separate
and excludes intervening memory writes. The source scheduler, primitive
contracts and fragment are distinct semantics. There is no end-to-end
compiler refinement, fairness or starvation guarantee, address reuse
proof, robust or recursive mutex coverage, Linux syscall proof, or glibc
source or binary validation here.

The [POSIX mutex](https://pubs.opengroup.org/onlinepubs/9799919799/functions/pthread_mutex_lock.html)
and [join](https://pubs.opengroup.org/onlinepubs/9799919799/functions/pthread_join.html)
contracts motivate the subset. The [futex model](../../Machine/MemInterface/V2/Sail/Futex/README.md)
records the Linux references. The atomic-word model credits the low-level
lock pattern in [glibc 2.39](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/sysdeps/nptl/lowlevellock.h).
No third-party implementation is bundled here.

## Reproduce

Run from the repository root with its pinned dependencies.

```sh
lake build --wfail +Silmaril.SSA.PthreadCSL.Clients +Silmaril.Machine.PthreadCSL.Handoff \
  +Silmaril.Process.PthreadCSL.Bridge +Silmaril.Process.PthreadCSL.Join
sed -E '/^\/--/d; /^theorem (retire|writer)_(direct|total)/i #count_heartbeats in' \
  Silmaril/Proofs/SSA/PthreadCSL/Clients.lean > /tmp/pthread-cost.lean
lake env lean -DautoImplicit=false -DwarningAsError=true /tmp/pthread-cost.lean
git ls-files '*/PthreadCSL/*.lean' | sed 's#/#.#g; s/\.lean$//' |
  xargs -I{} env SILMARIL_REPLAY_MODULE={} lake env lean tools/compiler-explorer/Replay.lean
```

The cost probe reports writer bundled, writer direct, parent bundled,
parent direct, in that order. Kernel replay trusts each module's imports.

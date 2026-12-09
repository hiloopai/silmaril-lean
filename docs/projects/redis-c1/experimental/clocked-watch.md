# Redis C1 clocked multi-database WATCH, effects, and framed replay

> **Landing status:**
> - **Tranche 1 (effect audit and ordered handler touches):**
>   [PR #6843](https://github.com/hiloopai/silmaril-lean/pull/6843), merged on
>   `main` (`1ec5bf73d63145f550bf989b09dc933aca4d7c1e`; PR CI run
>   [`46696874354`](https://github.com/hiloopai/silmaril-lean/actions/runs/46696874354)
>   green).
> - **Tranche 2 (typed clocked WATCH lifecycle and overlaps):**
>   [PR #6848](https://github.com/hiloopai/silmaril-lean/pull/6848), merged on
>   `main` (`d0f04965570e47bb8af722377959b99738e8603a`; PR CI run
>   [`46705110752`](https://github.com/hiloopai/silmaril-lean/actions/runs/46705110752)
>   green).
> - **Tranche 3 (bounded framed replay, RESP2 byte checker, and runtime suite):**
>   [PR #6851](https://github.com/hiloopai/silmaril-lean/pull/6851) merged on
>   `main` at [`4a6e1a8281be4d02d99af59ecbe91a1041761d6f`](https://github.com/hiloopai/silmaril-lean/commit/4a6e1a8281be4d02d99af59ecbe91a1041761d6f).
>   [PR CI run `48401250661`](https://github.com/hiloopai/silmaril-lean/actions/runs/48401250661)
>   passed.

This experimental profile extends
[Stage B4 (`ClockedTransaction`)](clocked-transaction.md) with ordered `(db,
key)` mutation/expiry touches, the typed clocked multi-database
`WATCH`/`UNWATCH` lifecycle, and bounded framed replay with complete RESP2
reply checking for fixed live ordinary clients on a standalone primary. It
targets Redis OSS **8.12.0 GA**, pinned at source commit
[`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`][server], full release tarball
SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd`, and
`linux/amd64` runtime image
`docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`
in [reference.json](../reference.json).

## Layer separation and exported modules

Keep checked Lean theorems, pinned-source audits, and finite RESP2 runtime
probes strictly distinct, and do not read any layer's theorem or command count
as full Redis coverage or C refinement.

| Layer | Module(s) | Scope | Audited theorem roots |
| --- | --- | --- | --- |
| Tranche 1: ordered handler effects ([PR #6843](https://github.com/hiloopai/silmaril-lean/pull/6843)) | `ClockedTransaction.Effects` ([Defs][fx-defs], [Thms][fx-thms], [Basic][fx-proof], [Checks][fx-checks]) | Annotates one admitted B4 handler invocation or supplied B3 active sample with ordered `(db, key)` touches (`Kind`, `retainedAfter`), preserving the full B4 slot | **14** public theorems in `Effects.Thms` |
| Tranche 2: typed WATCH lifecycle & overlaps ([PR #6848](https://github.com/hiloopai/silmaril-lean/pull/6848)) | `ClockedTransaction.Watch` ([Defs][w-defs], [Thms][w-thms], [Basic][w-basic], [Control][w-ctrl], [Checks][w-checks]) and `Watch.Overlap` ([Defs][w-ov-defs], [Thms][w-ov-thms], [B4][w-ov-b4], [Legacy][w-ov-legacy]) | Reusable per-client queues + ordered `Listeners`, `WATCH`/`UNWATCH`, `EXEC` preflight and abort precedence, exact B4 empty-listener bridge, and fixed-clock persistent legacy `SessionTransaction.Watch` bridge | **39** public theorems (`Watch.Thms`: 35, `Watch.Overlap.Thms`: 4; [ClockedWatchAxioms][w-axioms]) |
| Tranche 3: framed replay & RESP2 checker ([PR #6851](https://github.com/hiloopai/silmaril-lean/pull/6851)) | `ClockedTransaction.Watch.Wire` ([Defs][ww-defs], [Thms][ww-thms], [Replay][ww-replay], [Origins][ww-origins], [Checks][ww-checks]), `Wire.Overlap` ([Defs][ww-ov-defs], [Thms][ww-ov-thms], [Overlap][ww-ov-proof]), `Wire.Resp2` ([Defs][ww-r2-defs], [Thms][ww-r2-thms], [Resp2][ww-r2-proof]) | Bounded inline/RESP2 framing retaining consumed raw bytes, supplied SC index schedules, slot-to-frame origin proofs, watch-free B4 wire overlap, and complete per-client RESP2 byte checking | **18** WATCH wire roots (`Wire.Thms`: 14, `Wire.Overlap.Thms`: 3, `Wire.Resp2.Thms`: 1) + **4** shared framing/order roots = **22** ([ClockedWatchWireAxioms][ww-axioms]) |
| Runtime probe & differential runner ([PR #6851](https://github.com/hiloopai/silmaril-lean/pull/6851)) | [`probe_clocked_watch.py`][ww-probe], [`ClockedWatchWireDifferential.lean`][ww-diff] | Six pinned Redis 8.12.0 RESP2 scenarios; replays the four clock-independent captures byte-for-byte through Lean `Resp2.checkWire` | Empirical runtime evidence (separate from Lean proofs) |

## Admitted command and effect profile

This profile inherits B4's standalone-primary, ordinary live client, configured
DB, LP64 integer, string-size, and signed `+500` `TTL`/`EXPIRETIME` rounding
premises, as well as B4's framing bounds (64 KiB inline prefix cap, `INT_MAX`
argument count cap, canonical positive RESP2 arrays, and per-argument
`limits.maxBulkLen`).

- **Admitted data handlers:** plain `GET`, `SET`, `APPEND`, `GETRANGE`
  (including `SUBSTR`), `SETRANGE`, variadic `DEL`, the four expiry setters
  (`EXPIRE`, `PEXPIRE`, `EXPIREAT`, `PEXPIREAT`), the four expiry queries
  (`TTL`, `PTTL`, `EXPIRETIME`, `PEXPIRETIME`), and `PERSIST`.
- **Admitted session, transaction, and WATCH controls:** `SELECT`, `PING`,
  `ECHO`, B4's pre-lookup session errors (`SELECT` malformed/overflow, `PING` ≥ 2
  args) and malformed range-integer errors (`GETRANGE`/`SUBSTR`/`SETRANGE`),
  `MULTI`, `EXEC`, `DISCARD`, `WATCH` (minimum arity 2, checked against
  `ClockedArgv.Fits`), `UNWATCH` (exact arity 1), the audited absent name
  `SILMARIL-B4-NO-SUCH-COMMAND`, and command-table arity rejections
  (`WATCH`/`UNWATCH` wrong arity and B4 wrong-arity rejections, including
  wrong-arity rejections for deferred commands whose handlers never execute).
- **Explicitly excluded operations:** list handlers (`LPUSH`, `LPOP`),
  sorted-set handlers (`ZREM`, `ZSCORE`, `ZMSCORE`, `ZCOUNT`, and B4's
  `invalidScoreBound` sentinel), other `SET` options/forms, bulk DB operations
  (`FLUSHDB`, `SWAPDB`), and all other Redis commands. In the typed and wired
  WATCH interfaces, deferred handlers fail explicitly at admission
  (`.effect .outsideProfile` / `.outsideWatchProfile`) even inside `MULTI` or
  when a dirty flag would suppress storing the slot; an excluded slot in a
  seeded FIFO fails the entire `EXEC` with no partial state or reply.

## DB/key/event-not-diff semantics, retained vs. deleted touches, and expiry cutoffs

Post-state diffs cannot capture Redis `WATCH` invalidation. `Effects` emits an
explicit ordered list of `Effect := ⟨target : WatchedKey, kind : Kind⟩` values
routed through the issuing client's selected DB at execution (`execute_data`,
`execute_erases`), where `Kind` is `passiveExpiry | activeExpiry | write |
delete | deadlineSet | deadlineDelete | persist`:

- **Event-not-diff mutations:** `SET` signals `.write` even when overwriting an
  identical retained value (`set_effects`); successful `APPEND` signals even on
  an empty suffix; `SETRANGE` signals on any successful nonempty payload,
  including an identical overwrite (`setrange_effects`); an accepted future
  expiry assignment signals `.deadlineSet` even if the deadline is unchanged
  (`expiry_assignment`); `PERSIST` signals `.persist` only when an existing
  deadline is actually removed (`persist_effects`).
- **Ordered multi-touch handlers:** A lookup reaching an overdue entry emits
  `.passiveExpiry` before a handler error (`value_error`, when
  `reachesLookup = true`) or before a subsequent write (`SET` on an overdue
  key emits `[.passiveExpiry, .write]`). Thus passive deletion followed by
  recreation produces two distinct touches even though the key ends retained.
  Variadic `DEL` visits arguments left-to-right at first occurrence, signaling
  `.passiveExpiry` for an overdue retained entry and `.delete` for a live
  retained entry (`delete_effect_iff`, `delete_removes`).
- **Ordered retained vs. deletion delivery:** `Effect.retainedAfter` is `true`
  for `.write | .deadlineSet | .persist` and `false` for `.passiveExpiry |
  .activeExpiry | .delete | .deadlineDelete`. `Listeners` stores one ordered
  list preserving both per-client and per-`(db, key)` source `adlist` orders
  ([pinned `multi.c`][multi-c-delivery], [pinned `adlist.c`][adlist-c]):
  - Duplicate `WATCH` on the same `(db, key)` preserves the original snapshot
    (`add_duplicate`); fresh `WATCH` appends to both projections (`add_order`);
    unlinking preserves survivor order (`clear_order`).
  - Delivering a touch to a live watcher sets `dirty` and immediately
    unregisters **all** of that client's watched keys across all DBs
    (`deliver_invalidated`).
  - Delivering a deletion touch (`retainedAfter = false`) to a stale-at-`WATCH`
    registration clears its `stale` bit without dirtying the client and
    continues (`passive_or_active_delete`), so a later recreation invalidates
    that client.
  - Delivering a retained touch (`retainedAfter = true`) stops before the first
    stale watcher in per-key order (`retained_break`), matching Redis's `break`
    in `touchWatchedKey` and leaving later watchers untouched.
- **Strict vs. inclusive expiry cutoffs:**
  - **Strict (`deadline < now`):** logical expiry (`keyIsExpired`), `WATCH`
    registration snapshot, non-deleting `EXEC` preflight
    (`isWatchedKeyExpired`), and passive lookup cleanup (`expired_lookup`,
    `expired_iff`, `preflight_iff`; [pinned `db.c`][db-c-expire]). At exact
    equality (`deadline = now`), the retained entry remains lookup-visible.
  - **Inclusive (`deadline ≤ now`):** supplied active sampling
    (`Effects.sample` / `Watch.sample_due`, `expired_active`; [pinned
    `expire.c`][expire-c-active]) and accepted immediate expiry setter deletion
    (`expiry_assignment` when `when ≤ now`; [pinned
    `expire.c`][expire-c-immediate]).

## WATCH/UNWATCH lifecycle and abort precedence

- **`WATCH` admission and registration:** Inside `MULTI`, correct-arity `WATCH`
  runs immediately, replies `.watchInsideMulti` (`-ERR WATCH inside MULTI is
  not allowed`), and does **not** dirty the queue (`watch_inside`; [pinned
  queue gate][server-c-queue]). When idle and already `dirty`, `WATCH` replies
  `+OK` without adding registrations; when idle and clean, it snapshots
  `expired before k .lookup` per key on the selected DB (`watch_register`).
- **`UNWATCH`:** When idle, clears the client's registrations and `dirty` flag
  immediately (`idle_unwatch`). Inside `MULTI`, queues (`QUEUED`) while
  retaining its original invocation (`queue_unwatch`), executing only if `EXEC`
  runs its FIFO.
- **Abort precedence ([pinned `execCommand`][multi-c-exec]):**
  - Queue-dirty `EXECABORT` (`.execAbort .previousErrors`) takes precedence
    over watch-dirty or preflight-expired `nullExec` (`dirty_exec` vs.
    `watch_abort`). Neither branch runs any queued slots, and both clear the
    issuer's queue and watch scope.
  - Bad-arity `EXEC` (`Rejection.aborts = true`) immediately returns
    `.execAbort .wrongArity` and clears both queue and watch scope even on an
    idle connection (`bad_exec`).
  - Normal idle `EXEC` (`execWithoutMulti`) and idle `DISCARD`
    (`discardWithoutMulti`) preserve watches (`idle_controls`). Open `DISCARD`
    clears both queue and watches (`discard_open`).
  - Either dirty flag suppresses storing newly queued slots while still
    replying `QUEUED` (`watch_dirty_command`).
  - A clean `EXEC` unregisters the issuer before executing its FIFO at one
    outer snapshot (`exec_body`, `batch_frame`), so self-writes do not
    self-invalidate while peers receive each slot's effects at that slot's
    selected DB (`dispatch_peer`, `slot_other_db`).

## Exact B4 and legacy overlaps (and the `TimedWatch` mixed-DEL counterexample)

- **Typed B4 overlap (`Watch/Overlap/Thms.lean`):** Starting from empty
  listeners (`State.ofB4`), `dispatch_b4`, `advance_b4`, and `sample_b4` prove
  exact agreement with B4 on admitted calls, monotone advances, and configured
  DB samples.
- **Framed B4 overlap (`Watch/Wire/Overlap/Thms.lean`, #6851):** `decode_b4`,
  `replay_b4`, and `runWire_from_b4` lift watch-free B4 replays to watched wire
  replay at the same projected B4 events when handlers are admitted and
  supplied samples target configured DBs at their B4 pre-states, preserving
  replies, slot origins/states, and final state. Explicit boundary: B4 admits a
  missing-DB sample as a no-op, whereas watched replay excludes it
  (`.missingDatabase`).
- **Legacy persistent typed WATCH overlap (`Watch/Overlap/Thms.lean`):**
  `Legacy.dispatch_legacy` connects clocked `Watch` to the decoded persistent
  `SessionTransaction.Watch` model from
  [PR #6066](https://github.com/hiloopai/silmaril-lean/pull/6066) at a single
  fixed `now : Millis` with deadline-free stores (`Agrees`), covering legacy
  `WATCH`/`UNWATCH`/transaction controls, `GET`/`SET`/`DEL`, and shared session
  handlers (excluding `LPUSH`/`LPOP`). It preserves reversed per-client
  registration lists and logical replies; it makes **no** claim about
  across-client delivery order or timed effects.
- **`TimedWatch` mixed-DEL counterexample (`Watch/Checks.lean`):** Legacy
  `SessionTransaction.TimedWatch.coreEffects` groups `DEL` touches by kind
  (passive cleanup before explicit deletion), whereas Redis's
  `delGenericCommand` and `Effects.deleteEffects` emit touches in argument
  order ([pinned `db.c`][db-c-del]). On `DEL k j` where `k` is live and `j` is
  overdue, `Watch/Checks.lean` exhibits the exact divergence:
  - Ordered source effects (`Effects.deleteEffects`): `[k, j]`
  - Legacy `TimedWatch.coreEffects`: `[j, k]`
  Accordingly, **no timed/legacy equivalence is claimed**.

## Framed supplied SC order, origin/reply/retained-state proofs (#6851)

- **Bounded framing and supplied SC order (`Watch/Wire/Thms.lean`):**
  `Watch.Wire` reuses B4's frame reader and attaches each frame's exact
  consumed raw bytes and `argv` (`Frame`, `annotate_iff`, `decodeHistory_iff`).
  `runWire` is an executable partial recognizer (`runWire_iff`) over a
  caller-supplied `Schedule` (remaining-list SC choices, monotone `.advance`,
  and configured `.sample`), returning no partial result on exclusion.
  `wireReplay_order` proves every accepted replay uses all framed calls once in
  per-client program order (`SCOrder`); `wireReplay_complete` proves every
  `SCOrder`-legal relational trace has an executable supplied `Schedule`
  preserving event `shape`; `replay_typed_iff` projects framed observations to
  typed `Watch.runStep` traces.
- **Origin and retained-state proofs:** Every outer `Observation` retains its
  typed `Result`, ordered `effects`, `EXEC` slots, and retained post-states.
  `framed_raw`, `replay_slot_source`, `replay_slot_frame`, and
  `wire_slot_frame` link every executed `EXEC` slot back to an earlier outer
  frame in its originating client's raw byte log with complete occurrence
  metadata (`id`, `client`, `invoked`, `returned`, raw slice, `FrameAt`, and
  `Parses`).
- **Complete RESP2 reply checking (`Watch/Wire/Resp2/Thms.lean`):**
  `Resp2.checkWire_iff` verifies complete per-client RESP2 reply bytes indexed
  by original outer occurrence IDs, preserving `EXEC` slot order and
  distinguishing null arrays (`*-1\r\n`), empty arrays (`*0\r\n`), and
  `-EXECABORT` responses.

## Verification ledger and repeating the pinned Redis 8.12.0 suite

| Evidence kind | Scope & artifact | What it establishes (and does not) |
| --- | --- | --- |
| **Checked Lean statements** | `Effects.Thms` (14), `Watch.Thms` + `Watch.Overlap.Thms` (39, [`ClockedWatchAxioms.lean`][w-axioms]), `Watch.Wire` + `Overlap` + `Resp2` + 4 shared roots (22, [`ClockedWatchWireAxioms.lean`][ww-axioms]); `#guard` fixtures in `Effects.Checks`, `Watch.Checks`, `Watch.Wire.Checks` | Kernel-checked properties of the Lean models using only `propext`, `Classical.choice`, `Quot.sound`; includes exact-time equality (`deadline = now`) and supplied sample order. Does **not** prove Redis C refinement. |
| **Pinned-source audit** | Redis OSS 8.12.0 (`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, tarball SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd`); citations in `Effects/Defs.lean`, `Watch/Defs.lean`, `Watch/Wire/Defs.lean`, `Watch/Wire/Resp2/Defs.lean` | Aligns model rules with pinned C source lines. Human/agent source audit, **not** a mechanized C refinement theorem. |
| **Finite RESP2 runtime suite** | [`probe_clocked_watch.py`][ww-probe] + [`ClockedWatchWireDifferential.lean`][ww-diff] on pinned `linux/amd64` digest `sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` | Six scenarios (**173** total requests in the #6851 run): **85** deterministic clock-independent frames (`controls`: 28, `precedence`: 23, `routing`: 26, `binary_inline`: 8) matched byte-for-byte against Lean `Resp2.checkWire`; `passive` and `active_eventually` observe real elapsed deadlines, `DBSIZE` physical counts, and eventual active expiry only (polling loops account for the remaining requests; no runtime assertion on exact-equality cutoffs or active-expiry sample order). |

Run the pinned Redis 8.12.0 runtime suite from the repository root with
Docker (`--network host`, `linux/amd64`) and Lean available.

```sh
docker pull --platform linux/amd64 docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5
lake build --wfail +Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Checks
python3 -B tests/servers/redis-data/probe_clocked_watch.py --replay > clocked-watch-resp2.jsonl
```

Each scenario starts a fresh standalone `redis-server` container (`--network
host`, `--port 0`, private Unix socket, persistence disabled,
`--enable-debug-command local` for `passive` and `active_eventually`), records
exact request/reply octets to JSONL, and runs `ClockedWatchWireDifferential.lean`
on the four clock-independent captures.

## Deferred scope and VM / concurrency implications

- **Supplied SC tape is not schedule search or linearizability:** `Wire.runWire`
  validates one caller-supplied program-order sequentialization (`Schedule`)
  plus explicit `.advance` and `.sample` events. It does **not** explore
  interleavings, implement an autonomous scheduler, or prove concurrent
  linearizability or C refinement against live Redis.
- **Obligations for expanding the VM:** Extending the admitted handler set
  (lists `LPUSH`/`LPOP`, sorted sets `ZREM`/`ZSCORE`/`ZMSCORE`/`ZCOUNT`,
  extended `SET` options, or bulk DB operations such as `FLUSHDB`/`SWAPDB`,
  whose bulk dict iterator has a different watcher-removal constraint; [pinned
  bulk iterator][multi-c-bulk]) requires auditing every `signalModifiedKey`,
  `touchWatchedKey`, and `expireIfNeeded` call site, preserving the exact
  retained-vs-absent signal sequence at each touch point, and honoring
  execution-time DB routing and `EXEC` snapshot isolation.
- **Explicitly excluded from this profile:** list and sorted-set handlers and
  other out-of-profile commands, Cluster mode, eviction/OOM, client
  disconnect/cleanup, arbitrary ingress and the `client-query-buffer-limit`
  receive gate, automatic expiry scheduling (`activeExpireCycle`), and Redis C
  refinement.

[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[adlist-c]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/adlist.c#L123-L242
[db-c-del]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1467-L1489
[db-c-expire]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L3075-L3205
[expire-c-active]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L35-L54
[expire-c-immediate]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L677
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L101-L169
[multi-c-delivery]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L286-L437
[multi-c-bulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L449-L494
[server-c-queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137
[fx-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Effects/Defs.lean
[fx-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Effects/Thms.lean
[fx-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Effects/Basic.lean
[fx-checks]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Effects/Checks.lean
[w-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Defs.lean
[w-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Thms.lean
[w-basic]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Basic.lean
[w-ctrl]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Control.lean
[w-checks]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Checks.lean
[w-ov-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Overlap/Defs.lean
[w-ov-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Overlap/Thms.lean
[w-ov-b4]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/B4.lean
[w-ov-legacy]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Legacy.lean
[w-axioms]: ../../../../tests/servers/redis-data/ClockedWatchAxioms.lean
[ww-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Defs.lean
[ww-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Thms.lean
[ww-replay]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Wire/Replay.lean
[ww-origins]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Wire/Origins.lean
[ww-checks]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Checks.lean
[ww-ov-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Overlap/Defs.lean
[ww-ov-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Overlap/Thms.lean
[ww-ov-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Wire/Overlap.lean
[ww-r2-defs]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Resp2/Defs.lean
[ww-r2-thms]: ../../../../Silmaril/Servers/Redis/ClockedTransaction/Watch/Wire/Resp2/Thms.lean
[ww-r2-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedTransaction/Watch/Wire/Resp2.lean
[ww-axioms]: ../../../../tests/servers/redis-data/ClockedWatchWireAxioms.lean
[ww-diff]: ../../../../tests/servers/redis-data/ClockedWatchWireDifferential.lean
[ww-probe]: ../../../../tests/servers/redis-data/probe_clocked_watch.py

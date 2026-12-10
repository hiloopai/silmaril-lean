# Redis C1 reference inventory

Use Redis Open Source **8.12.0 GA**, tagged at
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. It gives C1 a released target
with sparse arrays, compressed bitmaps, key/hash-field/set-member expiry,
sorted-set batch moves and the bundled module stack. The exact source,
documentation, image and module identities are in [reference.json](reference.json).
[GA release][release] · [Tagged source][server] · [Redis documentation snapshot][docs]

- [inventory.json](inventory.json) is the generated command registry. It joins
  `COMMAND INFO` and `COMMAND DOCS` to the tagged core declarations in
  `src/commands/` and the in-tree vector-set registrations. Upstream recommends
  live discovery because it fills in implicit flags, ACL categories and key
  specifications. [Core metadata guide][metadata]
- [coverage.toml](coverage.toml) assigns every inventory family to one area and
  records cross-cutting obligations, examples, first-party roots and six
  implementation batches. `server`, `docs` and `modules` paths are relative to
  the repositories and commits in [reference.json](reference.json). The ledger
  gives the criteria for claiming coverage of a named profile.
- The [experimental blocking-list scheduler](blocking-lists.md) covers a
  scoped set of list-pop, producer, cancellation and timeout traces. Its
  [coverage shard](blocking-lists.toml) records the admitted forms and exclusions.
- [Standalone direct-channel Pub/Sub](pubsub.md) describes the experimental
  decoded RESP2/RESP3 model, its proof boundary and pinned multi-client probe.
  [Coverage shard](pubsub-coverage.toml)
- [Standalone pattern Pub/Sub](pattern-pubsub.md) extends the direct profile
  with decoded pattern subscriptions, a pinned byte-glob subset and delivery
  counting across both kinds. [Coverage shard](pattern-pubsub-coverage.toml)
- [Experimental hash-field deadlines](experimental/hash-field-deadlines.md)
  covers the decoded deadline family for one listpack hash.
- [Experimental counted hash commands with field deadlines](experimental/counted-hash-deadlines.md)
  covers HGETEX PERSIST/PXAT and HSETEX KEEPTTL/PXAT on listpack hashes.
  [Evidence shard](experimental/counted-hash-deadlines.toml)
- [Experimental atomic EVAL effects](experimental/atomic-script.md) links the
  decoded Lean model and the pinned standalone source and runtime checks.
- [Experimental stable-slot Cluster routing](experimental/stable-cluster.md)
  covers the decoded five-command core on a fixed owner map, with proofs
  and three-primary routing probes.
- [Experimental single-slot migration](experimental/slot-migration.md)
  extends that core with ASK, one-shot ASKING and TRYAGAIN during a legacy
  slot migration.
- [Experimental typed admissible histories](experimental/admissible-histories.md)
  connect completed client histories to exact serial replies and ending stores.
  [Evidence shard](experimental/admissible-histories.toml)
- [Experimental binary string wire histories](experimental/wire-string-histories.md)
  replay framed string, list, hash, and set operations on one typed store.
  [Evidence shard](experimental/wire-string-histories.toml)
- [Experimental clean framed EXEC with strings](experimental/wire-string-exec.md)
  replays the mixed framed router's commands as singletons and clean EXEC batches.
  [Evidence shard](experimental/wire-string-exec.toml)
- [Experimental clean typed EXEC](experimental/typed-exec.md) runs admitted
  transaction FIFOs as whole actions in completed histories.
  [Evidence shard](experimental/typed-exec.toml)
- The experimental typed choice-trace VM replays completed HGETALL and counted SPOP calls
  with explicit reply-order and sampling witnesses. [Profile](experimental/typed-choice-trace.md) ·
  [Evidence shard](experimental/typed-choice-trace.toml)
- **[Experimental Stage B1 clocked data store and key expiry](experimental/clocked-store.md)**
  ([PR #6803](https://github.com/hiloopai/silmaril-lean/pull/6803), merged) lifts key
  deadlines onto all seven `Data.Value` constructors with retained vs. logical
  state, explicit clamped advances, reply-free active samples, the nine expiry
  forms, an admitted typed data-handler subset, and a one-way bridge from legacy
  `Lifetime.Database`.
- **[Experimental Stage B2 clocked wire argv, unbatched replay, and clean EXEC](experimental/clocked-replay.md)**
  (runtime controls
  [PR #6809](https://github.com/hiloopai/silmaril-lean/pull/6809),
  [B2A #6810](https://github.com/hiloopai/silmaril-lean/pull/6810), and
  [B2B #6813](https://github.com/hiloopai/silmaril-lean/pull/6813), all merged
  on `main`)
  adds byte argv decoding (`ClockedArgv`, 22 names including `SUBSTR` mapped to
  `GETRANGE`), unbatched clocked histories (`WireHistory.Clocked`), an 8-form
  persistent `Foundation` projection (excluding `SUBSTR`), and clean
  `MULTI`/`EXEC` FIFO replay sharing one outer snapshot (`WireExec.Clocked`).
- **[Experimental Stage B3 multi-database clocked sessions and framed clean EXEC](experimental/clocked-session.md)**
  ([B3A #6822](https://github.com/hiloopai/silmaril-lean/pull/6822) and
  [B3B #6825](https://github.com/hiloopai/silmaril-lean/pull/6825), both merged
  on `main`)
  adds multi-DB standalone-primary clocked sessions (`ClockedSession`) with one
  global millisecond snapshot, connection-local `SELECT`, explicit `(db, key)`
  samples, exact DB0 B2A/B2B and persistent legacy `Session` overlaps
  (`ClockedSession.Overlap`), and bounded framed replay with clean
  `MULTI`/`EXEC` (`ClockedSession.Wire`).
- **[Experimental Stage B4 reusable clocked multi-database transactions](experimental/clocked-transaction.md)**
  ([PR #6837](https://github.com/hiloopai/silmaril-lean/pull/6837), merged on
  `main`)
  adds repeated per-client `MULTI`/`EXEC`/`DISCARD`/dirty-abort lifecycles over
  `ClockedSession.Server`, separating bounded frame/argv exclusions from
  dispatch rejections, bad-arity `EXEC` immediate precedence, and admitted
  handler errors, with exact B3 clean (`5 ≤ limits.maxBulkLen`) and fixed-clock
  persistent legacy `SessionTransaction` overlaps (`ClockedTransaction`,
  `ClockedTransaction.Wire`, `ClockedTransaction.Overlap`).
- **[Experimental clocked multi-database WATCH, effects, and framed replay](experimental/clocked-watch.md)**
  ([tranche 1 #6843](https://github.com/hiloopai/silmaril-lean/pull/6843),
  [tranche 2 #6848](https://github.com/hiloopai/silmaril-lean/pull/6848), and
  [tranche 3 #6851](https://github.com/hiloopai/silmaril-lean/pull/6851) merged on `main`)
  adds ordered `(db, key)` handler/sample touch effects
  (`ClockedTransaction.Effects`), the typed multi-DB `WATCH`/`UNWATCH`
  lifecycle with exact B4 and persistent legacy overlaps
  (`ClockedTransaction.Watch`, `Watch.Overlap`), and bounded framed replay with
  slot-origin proofs and complete RESP2 byte checking
  (`ClockedTransaction.Watch.Wire`, `Wire.Overlap`, `Wire.Resp2`).
- **[Experimental clocked replay for generated `XADD`: standalone, wire profile, typed clean `EXEC`, wire clean `EXEC`, mixed standalone, and typed mixed clean `EXEC`](experimental/stream-clocked-replay.md)**
  ([PR #7932](https://github.com/hiloopai/silmaril-lean/pull/7932), merged on
  `main` at `79b449c6449684d5c9713b4b73f28e871daecce7`; wire profile
  [PR #8008](https://github.com/hiloopai/silmaril-lean/pull/8008), merged on
  `main` at `4f0717e5d1259afcf1c8b726eb7ab0eff02fa123`; typed clean-`EXEC`
  shared-snapshot replay
  [PR #8044](https://github.com/hiloopai/silmaril-lean/pull/8044), merged on
  `main` at `3065e70a3b3a5c5e1282f7f6070121d142251974`; wire clean-`EXEC`
  generated-`XADD` replay
  [PR #8982](https://github.com/hiloopai/silmaril-lean/pull/8982), merged on
  `main` at `20e5046803468133dfa875379224924e3d7cf151`; mixed standalone wire
  replay
  [PR #9039](https://github.com/hiloopai/silmaril-lean/pull/9039), merged on
  `main` at `af6b3df64a99fe3ff6aa8f42a955ea0af69ae5aa`; typed mixed clean-`EXEC`
  batch
  [PR #9710](https://github.com/hiloopai/silmaril-lean/pull/9710), merged on
  `main` at `731859fe742658ab16dba2f983802c61c532e660`)
  adds the `semantic-only` execution-order typed snapshot trace layer
  (`Data.Stream.Generated.ClockedReplay`, `replayTrace_iff`, bare-`*`
  backward-clock compensation, `<ms>-*`/explicit time erasure), the
  independently named generated-`XADD`-only serial prefix wire profile
  (`StreamArgv.ClockedGenerated`, `wireReplay_spec`) for
  `XADD key [NOMKSTREAM] (* | <ms>-*) field value ...` over RESP2 and inline
  frames with one explicit time per execution, typed clean-`EXEC`
  shared-snapshot replay (`Data.Stream.Generated.ClockedExec`,
  `execBatch_iff`, `execResult_iff_atomicWith`, `originIndex_eq`,
  `clockInsensitive_batch`) for nonempty generated-`XADD` FIFOs sharing one
  outer execution-unit snapshot, a narrow wire clean-`EXEC` prefix replay
  profile (`Data.Stream.Generated.ClockedExec.Wire`, `wireExecReplay_iff`,
  `wireExec_atomicWith`, `wireExec_fifoOrigin`) for bare `MULTI`, a positive
  supplied count `n` of generated `XADD` frames, and bare `EXEC` across both
  inline and RESP2 encodings with one explicit shared snapshot, exact suffix
  retention, and inner slot replies only, a mixed standalone wire replay
  profile (`Data.Stream.Generated.ClockedReplay.Mixed`, `classifyArgv`,
  `decode_disjoint`, `listReplay_iff`, `listReplay_agrees`,
  `wireReplay_forward`) combining clocked generated `XADD` with clock-free base
  `WireHistory` commands (lists, hashes, sets) on a shared `Data.Store` with
  argv-byte routing, a timestamp-only external schedule (ignored by legacy
  commands), exact reply/store/suffix outputs, unconditional `iff` on generated
  `XADD` + list commands, soundness-only `wireReplay_forward` for executable
  deterministic legacy outcomes (not complete across choice-bearing hash/set
  operations), and kernel witnesses without a dedicated pinned Redis 8.12.0
  runtime probe, and a typed nonempty mixed clean-`EXEC` FIFO batch layer
  (`Data.Stream.Generated.ClockedReplay.Mixed.Exec`, `mixedExecBatch_iff`,
  `atomicWith_iff_mixedExecBatch`, `clockFree_insensitive`,
  `listReplay_of_framed`) over clocked generated `XADD` and nonblocking list
  slots sharing one supplied `UInt64` snapshot on a common `Data.Store` (with
  `WRONGTYPE` preserved without dropping later slots, list-only clock
  insensitivity, a structural `FramedSlots` bridge to standalone `listReplay`
  at a repeated timestamp with untouched suffix, and kernel witnesses with
  pinned source reading only and no dedicated runtime probe); wire mixed
  `MULTI`/`EXEC` envelope parsing (PR #9710 is typed-only), full command
  parsing or coverage, dirty queues, `WATCH`, `DISCARD`, general transaction
  dispatch (and transactions altogether in the mixed standalone profile),
  nondeterministic hash/set slots in mixed `EXEC`, multi-client concurrency,
  wire reply envelope encoding (`+OK`/`+QUEUED`/`*N\r\n`), key-expiry
  integration, full client scheduling, raw Redis time-trace extraction, and
  bare-`*` admission in `StreamArgv`/`WireHistory.Streams`/`WireExec.Streams`
  remain outside these tranches.
  [Semantic evidence](experimental/stream-clocked-replay.toml) ·
  [Wire evidence](experimental/stream-clocked-wire.toml) ·
  [Typed EXEC evidence](experimental/stream-clocked-exec.toml) ·
  [Wire EXEC evidence](experimental/stream-clocked-exec-wire.toml) ·
  [Mixed standalone evidence](experimental/stream-clocked-replay-mixed.toml) ·
  [Mixed typed EXEC evidence](experimental/mixed-exec-batch.toml)
- **[Final coverage reconciliation (post-#6615 / #6647 / #6792)](reconciliation.md)**
  reconciles this pinned `8.12.0` baseline against `main` (`13a1241e2a`; last
  Redis merge `#6792` at `a463eb1677`), separating formal models (**150 / 468**,
  including standalone `#6783` `PFCOUNT`/`PFMERGE`, plus `#6788` HLL histogram
  and `#6791` generated `XADD` IDs), raw argv parsers (**125** = **113** wired
  + **12** unwired), wire framing/drivers, typed histories/clean `EXEC`
  (**111** unbatched / **113** clean `EXEC` incl. `MULTI`/`EXEC` across all 14
  sequential shards via `WireHistory.SortedAdd`/`WireExec.SortedAdd`), runnable
  VMs, finite empirical checks, unproved C refinement (**0 / 150**), and the
  clocked `Data.Store` key-expiry + session staging (Stage B1 now in
  [experimental/clocked-store.md](experimental/clocked-store.md)).
- [Experimental architecture, composition, and coverage guide](experimental/architecture-and-coverage.md)
  traces binary framing through typed handlers to client histories and compares
  consistency and composition boundaries (historical snapshot at `a5d72da9e`;
  use [reconciliation.md](reconciliation.md) for current counts and slices).
- [Experimental framed argv grammars](experimental/string-argv.md):
  [list-argv](experimental/list-argv.md), [hash-argv](experimental/hash-argv.md),
  [set-argv](experimental/set-argv.md), and [string-argv](experimental/string-argv.md)
  (19 binary string forms); composed in
  [mixed wire histories](experimental/wire-admissible-histories.md),
  [binary string wire histories](experimental/wire-string-histories.md),
  [clean framed EXEC](experimental/wire-exec.md),
  [clean framed EXEC with strings](experimental/wire-string-exec.md),
  [foundation wire replay](experimental/wire-foundation.md),
  [keyspace wire replay](experimental/wire-keyspace.md),
  [dense bitmap wire replay](experimental/wire-bitmaps.md),
  [BITPOS and BITOP wire replay](experimental/wire-bitmaps-extended.md),
  [sorted-set wire replay](experimental/wire-sorted-sets.md),
  [bounded stream wire replay (explicit IDs, exact XTRIM, trimmed XADD, bare and both-order NOMKSTREAM, plus separately named generated-aware `<ms>-*` profile)](experimental/wire-streams.md),
  [sparse-array wire replay](experimental/wire-arrays.md),
  [cumulative hash wire replay](experimental/wire-hashes.md),
  [packed-bitfield wire replay](experimental/wire-packed-bitfields.md),
  [bounded PFADD wire replay](experimental/wire-hyperloglog.md),
  [bounded LCS wire replay](experimental/wire-lcs.md),
  [sorted-set score reads](experimental/wire-sorted-scores.md),
  [exact ZCOUNT replay](experimental/wire-sorted-count.md), and
  [exact integer ZADD replay](experimental/wire-sorted-add.md).
- Sequential `Data.Store` binding shards (14 reconciled by
  [reconcile_sequential.py](experimental/reconcile_sequential.py)):
  [foundation](data-bindings.toml), [strings](data-bindings-strings.toml),
  [lists](data-bindings-lists.toml), [hash](data-bindings-hash.toml),
  [counted hash](data-bindings-hash-counted.toml), [sets](data-bindings-sets.toml),
  [sorted sets](sorted-set-bindings.toml), [sparse arrays](data-bindings-arrays.toml),
  [streams](data-bindings-streams.toml), [keyspace](data-bindings-keyspace.toml),
  [dense bitmaps](data-bindings-bitmaps.toml),
  [packed bitfields](data-bindings-packed-bitfields.toml),
  [LCS](lcs.md), and [HyperLogLog](data-bindings-hyperloglog.toml).

## Inventory scope

| Profile | Top-level entries | Entries including registered subcommands |
| --- | ---: | ---: |
| Standalone core with in-tree vector sets | 316 | 468 |
| Standalone core with all four bundled modules | 461 | 693 |
| Cluster core with in-tree vector sets | 316 | 468 |
| Cluster core with all four bundled modules | 460 | 689 |
| Sentinel with its own registry | 15 | 73 |

The union has **715 discoverable entries**. The inventory also includes
`BITCONVERT` and `BITROAROP`, which are hidden from ordinary clients, and
`SFLUSH`, which upstream code generation skips as experimental. Counts include
containers, aliases, deprecated entries and visible admin or debug names.
They count registered subcommands individually and leave handler-parsed forms
such as `CLUSTER MIGRATION STATUS` within their registry entry.
[Visibility and dispatch][dispatch] · [Upstream generator][codegen]

- **Core and vector sets.** The four server profiles share 455 visible core
  entries and 13 vector-set registrations. Vector sets are distributed in-tree,
  loaded through the module API and included by default. `SKIP_VEC_SETS=yes`
  selects a build that omits them. [Build switch][build] · [Registrations][vectors]
- **Bundled modules.** Standalone discovery adds 225 entries from RedisBloom
  (52), RediSearch (125), RedisJSON (25) and RedisTimeSeries (23). These are
  separately pinned loadable components. Cluster discovery omits `FT.CONFIG`
  and its three registered subcommands. The bundle catalog includes discoverable
  underscore/debug names such as `_FT.DEBUG`. Private module IPC, test-only or
  conditional registrations and alternate module builds require source audits
  in their own profiles. [Bundled manifest][bundle] · [RediSearch registration][search]
- **Deployment modes.** Sentinel has 22 entries absent from server modes.
  The two core registry sets for standalone and cluster are identical.
  Cluster admissibility, replication roles, loading, ACLs and protected
  commands are runtime guards. The inventory probes boot a single Cluster node
  without peers or slots. The coverage ledger records the remaining obligations
  for replication, failover, routing, persistence and event traces. [Command dispatch][dispatch] · [Cluster routing][cluster]

Rows use lowercase names with `|` for registered subcommands.
`reported_name` preserves differing `COMMAND INFO` spelling. A row's
`profiles` records discovery. An empty list has a source-only
`visibility` reason. `group` preserves the Redis group and `family`
assigns vector sets and bundled commands to their implementation families.
The fixture retains effective arity, flags, ACL, tips and key specs where
reported. Argument grammars, reply semantics and invocation-specific key
extraction need the referenced definitions, handlers and tests. In particular,
discovery does not establish that a command can run in a given state.

The initial Lean core can use batches 1–3 to choose explicit observation
boundaries. Batches 4–6 cover admin and durability, distributed modes, and
the vector-set and module interfaces. The ledger tracks optional transport and
build choices, open plugin interfaces and host boundaries. It describes
formalization requirements and carries no conformance or completed-proof claim.
Silmaril's planned Redis container refinement has a separate executable and
machine boundary. [Container plan](../systems/containers.md#real-images-loading-redis)

## Generate and check

Run from the Silmaril repository root with Git, Python 3.11+ and a Docker daemon
with Linux host networking and `linux/amd64` support.

```sh
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/generate_inventory.py /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/generate_inventory.py /tmp/redis-8.12.0 --check
```

The generator checks the checkout SHA and reads tracked source, verifies the
bundle manifest refs and confirms each runtime mode and loaded module version
with `HELLO 3`. It then reconciles name sets and metadata, validates the
ledger's family assignments, examples and Redis source paths, and checks the
fixture byte for byte in `--check` mode. Docker fetches the platform image by
digest when needed. The [image recipe][image] verifies the
[full release tarball][tarball] by SHA-256 and changes the Redis
`protected-mode` default for the image. Treat the image as a registry oracle
with its own build profile.

The probes start server processes directly over private Unix sockets with
the client TCP port disabled. The bundled profiles explicitly load the four
shipped libraries. Cluster requires a temporary loopback-only bus port.
The probe acknowledges that local bus boundary with
`cluster-bus-port-protected-mode no`. Each profile starts from a fresh directory.

## Experimental timed WATCH

The standalone decoded profile combines the five core data commands, key
lifetime, per-DB sessions and watched transactions. A caught expiry at EXEC
preflight leaves the retained key in place. Active and passive cleanup can
remove the key and send separate WATCH signals. The Lean fixtures exercise
lookup and active expiry at exact deadline equality using supplied timestamps,
and the runtime probe tests the fixed EXEC snapshot with a queued delay.
[Coverage, cases and exclusions](experimental/timed-watch.toml) ·
[Pinned WATCH implementation][multi] · [Pinned expiry implementation][expire]

Run from the repository root with the pinned checkout and Docker available.

```sh
lake build --wfail +Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Checks
python3 -B docs/projects/redis-c1/experimental/check_timed_watch.py --source /tmp/redis-8.12.0
```

[release]: https://github.com/redis/redis/releases/tag/8.12.0
[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[docs]: https://github.com/redis/docs/tree/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content
[metadata]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/README.md
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c
[codegen]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/utils/generate-command-code.py#L523
[build]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/Makefile#L359
[vectors]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/modules/vector-sets/vset.c#L2339
[bundle]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/modules/modules.yaml
[search]: https://github.com/redisearch/redisearch/blob/2cb41792d2e075ea0950172659d47f7e074dedf2/src/module.c#L5180
[cluster]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c
[image]: https://github.com/redis/docker-library-redis/blob/e41cf8112292226a063b81737c5478952488da76/debian/Dockerfile
[tarball]: https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
[multi]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c
[expire]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c

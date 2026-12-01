# Stage 1 sorted-set score reads

The experimental Redis OSS 8.12.0 profile admits `ZSCORE key member` and
`ZMSCORE key member [member ...]` in unbatched replay and clean EXEC. It
inherits inline and positive RESP2 multibulk framing, the configured LCS
bulk limit in [1 MiB, 16 GiB], and the fixed per-run HyperLogLog sparse
limit. It covers finite completed histories in database 0 on the modeled
standalone primary. Command names use whole-token ASCII case folding. Keys
and members are opaque bytes, including empty, NUL and non-ASCII operands.
[Runtime and source pins](../reference.json) · [Inherited profile](wire-lcs.md)

Stage 1 was audited against Silmaril main
`c1e7386cb92c94d2c9b70fab20bf3e880c7f2bea`. The landed five-route sorted-set
grammar supplies rank reads and removal. The landed LCS profile supplies the
current typed union, logical error vocabulary and configured framing. The
two new forms contribute two raw argv names and two byte routes. Totals
become 123 raw argv names, 109 unbatched data names and 111 clean EXEC names
including `MULTI` and `EXEC`. The typed union still contains 111 data entries
across 14 shards. [#6459](https://github.com/hiloopai/silmaril-lean/pull/6459) ·
[#6579](https://github.com/hiloopai/silmaril-lean/pull/6579) ·
[#6601](https://github.com/hiloopai/silmaril-lean/pull/6601)

## Logical observations and replay

- A successful `ZSCORE` projects one `Option Score` to `.score score` or
  `.null`. A successful `ZMSCORE` projects its ordered list of optional
  scores to an array with one entry per member occurrence, including duplicates
  and missing members. A missing key yields a scalar null or an all-null array.
  A key of another type yields the existing `WRONGTYPE` handler error.
  [Typed steps](../../../../Silmaril/Servers/Redis/Data/SortedSets/Thms.lean)
- `ScoreObservation.reply_injective` proves that equality of projected logical
  replies implies equality of the entire typed observation, distinguishing
  scalar and array, exact represented scores and missing items in every position.
  Projection passes the original `Score` through, including both infinities
  and all finite values in the domain. `Score` admits non-NaN binary64 bits
  with a single canonical zero. `Score.ofBits?` identifies negative and
  positive zero when admitting a score. The read projection itself performs
  no normalization. [Score domain](../../../../Silmaril/Servers/Redis/Data/SortedSets/Value/Defs.lean) ·
  [Projection](../../../../Silmaril/Servers/Redis/Data/SortedSets/ScoreObservation/Thms.lean)
- The compositional router injects decoded commands into the existing
  sorted-set arm. Its handler relation is the cumulative LCS relation, including
  inherited partiality and relational choices. `sortedSet_step_iff` relates the
  route to the original typed atomic handler with the full next store and an
  injective error lift. Both score reads leave the full store equal to the input,
  including on wrong type. Framing preserves the exact suffix on both admission and
  argv rejection. Clean EXEC reuses the typed FIFO, with its original invocation
  and return slots, frame IDs and handler results. The kernel witnesses mix
  score reads, `ZREM`, `LCS` and both `SPOP` sample/residual-store pairs.
  [Replay proofs](../../../../Silmaril/Servers/Redis/WireHistory/SortedScores/Thms.lean) ·
  [FIFO proofs](../../../../Silmaril/Servers/Redis/WireExec/SortedScores/Thms.lean) ·
  [Kernel witnesses](../../../../Silmaril/Servers/Redis/WireExec/SortedScores/Checks.lean)

Excluded forms include missing keys or members **as argv operands**, extra
`ZSCORE` operands, and NUL-suffixed command names. `ZCOUNT`, `ZADD` (including
`INCR`), `ZINCRBY`, `ZRANK`/`ZREVRANK WITHSCORE`, and `ZRANGE`
`BYSCORE`/`BYLEX`/`LIMIT`/`WITHSCORES` stay outside this byte profile.
In particular, open and closed range endpoints are future score-input syntax.
Stage 1 adds zero score-input grammar. The scope excludes Redis decimal reply
encodings, general binary64 parsing and formatting, RESP3, expiry, eviction,
allocation failures, transport timing, WATCH, dirty EXEC, and VM extensions.

## Pinned Redis findings

The full Redis release asset SHA-256 is
`e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd`. The
fixture checks the cited source files against commit
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2` and the inventory rows for
`zscoreCommand` (arity 3) and `zmscoreCommand` (arity −3).
[Release asset][release] · [ZSCORE registration][zscore-reg] · [ZMSCORE registration][zmscore-reg]

- `zscoreCommand` replies with a scalar null on missing key or member.
  `zmscoreCommand` checks type before emitting its array. Both the per-member
  loop and the B+ tree lookup loop emit one result for each input position. The
  tree fetches members in chunks of up to 16 and uses a found bit for each.
  [Handlers][handlers] · [Batch size][batch-size] · [B+ tree score lookup][btree]
- `zzlInsertAt` can store a score as an integer via `double2ll`, which
  turns `-0.0` into integer zero. The listpack read uses the integer or
  parses the stored string. The B+ tree keeps doubles, so it can retain the
  sign of a seeded zero. In the fixture, an external `ZADD` seed of `-0`
  yields raw RESP2 bulk contents `0` in listpack and `-0` in B+ tree for
  both read commands. The comparison maps either zero to canonical typed zero.
  [Listpack write][listpack-write] · [Listpack read][listpack-read] ·
  [Score dispatch][dispatch] · [Zero and integer formatting][format]
- `addReplyDouble` formats RESP2 bulk strings through `d2string`, with
  dedicated infinity and zero branches, integer formatting when possible,
  and `fpconv_dtoa` otherwise. The fixture decodes bulk contents to binary64
  only at expected score positions. It compares both infinities, both largest
  finite magnitudes, both least subnormal magnitudes, the least positive
  normal, `±2^53`, and two adjacent fractional bit patterns. It uses
  `ZADD` for setup and `ZRANGE WITHSCORES` to inspect the full sorted sets.
  These are finite observations against the pin. Redis C refinement is unproved.
  [RESP2 output path][output] · [Double formatting][format]

## Reproduction

Build from the repository root, with Docker available for the finite oracle.
Each Redis run uses the pinned Linux amd64 image and host networking.

```sh
lake build --wfail Silmaril.Servers.Redis.WireExec.SortedScores.Checks \
  Silmaril.Servers.Redis.WireExec.SortedSets.Checks Silmaril.Servers.Redis.WireExec.Lcs.Checks
lake env lean -DwarningAsError=true tests/servers/redis-data/WireSortedScoresAxioms.lean
bash scripts/check-layout.sh

curl -fL -o /tmp/redis-8.12.0-full.tar.gz \
  https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
curl -fL -o /tmp/redis-8.12.0-commit.tar.gz \
  https://codeload.github.com/redis/redis/tar.gz/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
python3 -B tests/servers/redis-data/check_wire_sorted_scores.py \
  --release-archive /tmp/redis-8.12.0-full.tar.gz --source-archive /tmp/redis-8.12.0-commit.tar.gz
```

For each listpack/B+ tree and inline/multibulk pairing, the oracle compares 26
sequential replies and full stores, the 26-frame pipeline and all 26 EXEC
slots. The `ZMSCORE` vectors include lengths 15, 16, 17, 32 and 33. It also
checks five arity and two NUL-name boundary pipelines per pairing, checking
the following frame in each pipeline. Redis's command-table hash uses full
SDS bytes while the comparison uses C strings, so the fixture accepts
unknown command or a lookup of the unsuffixed spelling at that excluded
boundary. An eight-frame mixed-family run per storage encoding compares
the selected `SPOP` reply and its corresponding full residual store.
[Command table][command-table] · [Case comparison][case-compare] · [SDS hash][case-hash] ·
[Lean corpus](../../../../tests/servers/redis-data/WireSortedScoresDifferential.lean) ·
[Live oracle](../../../../tests/servers/redis-data/check_wire_sorted_scores.py) ·
[Transitive axiom audit](../../../../tests/servers/redis-data/WireSortedScoresAxioms.lean)

[release]: https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
[zscore-reg]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/zscore.json
[zmscore-reg]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/zmscore.json
[handlers]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L4807-L4862
[batch-size]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.h#L88-L92
[btree]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.c#L3406-L3468
[listpack-write]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1275-L1292
[listpack-read]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L968-L994
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1707-L1724
[output]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L1128-L1162
[format]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L690-L750
[command-table]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L663-L671
[case-compare]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L386-L391
[case-hash]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L431-L433

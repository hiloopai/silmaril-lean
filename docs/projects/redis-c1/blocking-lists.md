# Experimental blocking-list scheduler

This C1 slice models decoded `BLPOP`, `BRPOP`, `LPUSH`, `RPUSH` and
`CLIENT UNBLOCK id ERROR` on one Redis OSS 8.12.0 GA standalone primary.
A producer can also run a nonempty push-only `EXEC`. The scheduler reuses
the ordinary list handler for both pushes and successful single-item pops.
The source and image are pinned to commit
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2` and the Linux amd64 image in
the C1 reference. [Coverage shard](blocking-lists.toml) · [Reference pins](reference.json) · [Model](../../../Silmaril/Servers/Redis/BlockingLists/Defs.lean)

## Profile

- DB 0 starts with absent keys and nonempty lists of byte strings. There is
  no expiry or eviction. All commands are authorized and use fixed connection
  identities with one outstanding command per client. A parked connection
  cannot issue another command until its pending request completes. Scheduler
  occurrence IDs distinguish successive blocking requests on the same
  connection. [Registration and removal][registrations]
- The model takes already decoded, nonempty key and item sequences.
  `BLPOP` removes from the left and `BRPOP` from the right. Observations
  include logical RESP2 two-bulk success, null array on timer completion,
  and the separate cancellation error. The producer's logical push reply
  is its list length before the ready drain. The model observes server
  transitions and leaf command replies. Network delivery, `MULTI` queue
  replies, and the outer `EXEC` array are outside that boundary.
  [Blocking handler][pop] · [Timeout reply][null-reply] · [Push handler][push] · [EXEC][exec]
- The clock ranges over monotonic integer milliseconds
  `0 ≤ now < 2^63 − 60000`. A decoded timeout is a whole number from 0
  through 60 seconds. Zero registers with no deadline. A positive timeout
  records `now + 1000 * seconds` at registration, with signed LP64
  headroom. The clock advances at scheduler boundaries. A timer poll can
  complete the sole due request at an idle boundary only after its deadline.
  Empty polls have no observation. Polls with multiple due requests and
  advancement beyond the time domain are excluded. Redis orders those
  polls by deadline and then client ID. [Timeout parsing and scan][timeout]
- An unblocked caller can issue explicit `CLIENT UNBLOCK id ERROR`.
  On a waiting target the caller gets integer 1 and the target gets
  `UNBLOCKED`. On a target without a waiting request the caller gets 0.
  Either timeout or cancellation removes the registration across all
  watched keys and leaves the data store unchanged.
  [Cancellation command][cancel] · [Terminal unblock paths][terminal]

## Processing order

1. Redis parses the timeout before looking up keys. The immediate handler
   scans argv and stops at its first existing key. For the admitted list-only
   data this is the first ready key. On a miss, the client registers on each
   distinct key at the tail of its wait queue. [Blocking handler][pop] · [Registration][registrations]
2. In the push-only profile a push creating a watched key signals ordinary
   list blockers. An existing-list push signals the separate nonempty-waiter
   type used by other commands. Redis deduplicates ready keys and appends
   their first signals in order. It drains these signals after the top-level
   command returns, so every push inside an admitted `EXEC` runs before any
   wake. The model emits the entire push unit in one transition and permits
   only ready-queue processing until that queue is exhausted.
   [Creation][creation] · [Push handler][push] · [Ready signals][signals] · [Dispatch][dispatch]
3. The head ready key selects the earliest remaining registered client
   watching it, while that key still holds a list. Redis releases the
   client's registrations and reruns its pending command with the original
   argv. The popped key can therefore differ from the trigger. In this
   profile the trigger's list guarantees a successful retry, and the pop
   itself cannot create another ready signal. [Ready drain][drain] · [Retry][retry]
4. Command dispatch drains readiness without checking the timeout table first.
   In the separate before-sleep path, Redis checks due timeouts before
   draining any ready keys there. The model places a timeout poll at an idle
   boundary. A push processed after the deadline but before a poll can
   still serve a waiting client. Once a poll completes it, a later push
   cannot serve that occurrence. [Dispatch][dispatch] · [Before sleep][terminal] · [Timeout scan][timeout]

For example, given argv `[a, b]`, an immediate request chooses `a` when
both keys are populated. A parked request chooses `b` if a standalone push
makes `b` ready first. If a push-only `EXEC` creates `b` and then `a`,
an older waiter on `a` alone is bypassed when the `b` signal selects the
multi-key waiter. That waiter reruns argv, pops `a`, and leaves the older
waiter parked. [Checked Lean traces](../../../Silmaril/Servers/Redis/BlockingLists/Checks.lean)

## Exclusions and verification

Wrong-type and timeout parsing errors are outside the model. In Redis,
an invalid timeout wins before key lookup, and a wrong type encountered
before a ready list wins over that list. Fractional timeouts use Redis's
ceiling-to-milliseconds calculation and are excluded. A blocking pop
inside `EXEC` can return null immediately when it would have parked.
The probes check those boundaries separately. The model also excludes
disconnect and reconnect, `CLIENT UNBLOCK TIMEOUT`, pipeline buffering,
mixed transaction contents, `WATCH`, Lua and functions, streams, blocking
sorted sets, the move family, and counted blocking pops. [Blocking handler][pop] · [Timeout parsing][timeout] · [EXEC][exec]

Lean proves exact ordinary schedule projection when there are no successful
blocking pops, legality of every successful pop using the existing atomic
handler, at-most-once completion, unchanged data on timeout and cancel, and
the restriction on steps during the ready drain. Checked traces and runtime
probes are separate evidence. The slice makes no implementation-refinement,
general fairness, or liveness claim. [Theorems](../../../Silmaril/Servers/Redis/BlockingLists/Thms.lean)

The upstream test basis includes existing and multi-key selection, repeated
keys, empty and invalid timeouts, and the no-block `EXEC` boundary. The local
probes wait for per-client blocked flags before issuing a producer command.
The natural timeout probes read the terminal reply with a wide socket
deadline and do not assert exact elapsed time. [Selection tests][tests-selection] · [Duplicate keys][tests-duplicates] · [Timeout tests][tests-timeout] · [EXEC test][tests-exec] · [Runnable probes](../../../scripts/check-redis-blocking-lists.py)

```sh
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
lake build --wfail +Silmaril.Servers.Redis.BlockingLists.Checks
scripts/check-layout.sh
python3 -I docs/projects/redis-c1/check_blocking_lists_coverage.py /tmp/redis-8.12.0
python3 -B scripts/check-redis-blocking-lists.py
```

[pop]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c#L1306-L1382
[push]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c#L484-L535
[creation]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L468-L471
[registrations]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L400-L469
[signals]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L498-L552
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5139
[drain]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L618-L678
[retry]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L722-L762
[exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L161-L214
[timeout]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/timeout.c#L62-L194
[cancel]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4776-L4809
[null-reply]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L238-L252
[terminal]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/blocked.c#L799-L853
[tests-selection]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/list.tcl#L670-L742
[tests-duplicates]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/list.tcl#L828-L849
[tests-timeout]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/list.tcl#L1327-L1401
[tests-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/multi.tcl#L725-L740

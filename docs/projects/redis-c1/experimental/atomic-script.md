# Experimental atomic EVAL effects

The slice models a decoded EVAL on a standalone Redis OSS 8.12.0 primary, on
one already selected logical database. The available handlers are `GET`, plain
`SET`, `DEL`, `LPUSH` and count-free `LPOP`. The only modeled handler error is
`WRONGTYPE`. The initial state can be any store in the five-command core.
[Core contract](../../databases/redis.md) · [Coverage shard](atomic-script.toml) · [Pinned release and image](../reference.json)

`Scope` contains the byte vectors for `KEYS` and `ARGV` after a valid EVAL key
count. `Operand` uses a zero-based `Fin` index for each decoded one-based Lua
access and also admits literal bytes. The standalone server accepts keys from
literals or `ARGV`, including when `numkeys` is zero. Redis's scripting API
asks callers to declare accessed keys in `KEYS` for deployment portability. The
model follows the observed behavior of the standalone server. `Store` is the
caller's selected database as supplied to the model.
[EVAL argument split][eval-split] · [One-based byte arrays][lua-array] · [Selected DB and default RESP][script-db] · [Standalone guard][standalone] · [Pinned API docs][lua-api]

`Program` models a finite sequence of decoded calls, returning a value or the
result of a call, and a branch on the error table from a protected call. A
fallthrough can be decoded as `returnValue .nil`. A raising `redis.call` records
the failed handler and terminates the script. `redis.pcall` returns an error
table that the program can discard, return, or use to choose a continuation.
Effects from completed handlers are carried into each continuation. If an
error is raised, effects before the error are retained and later calls are
skipped. The script evaluator reuses the ordinary core step function.
[Lua dispatch and raise flag][call-mode] · [Ordinary command dispatch][script-call] · [Pinned reply tests][upstream-tests] · [Pinned wrong-type test][upstream-wrongtype]

| Core reply | Lua value in a protected call or on success | Direct return from EVAL |
| --- | --- | --- |
| Status OK | `{ok = 'OK'}` | Status OK |
| Bulk bytes | Lua string | Bulk bytes |
| Integer | Lua number | Integer |
| Null | Lua `false` | Null |
| `WRONGTYPE` | `{err = …}` from `redis.pcall` | `WRONGTYPE` |

Under the default script protocol, `false` and `nil` both return null, `true`
returns integer 1, and the string `'OK'` returns bulk bytes. Integers are
abstract exact nonnegative values and the comparison with Lua applies at
exactly representable values. The model observes the error class. The live
probe also checks that the raised `WRONGTYPE` includes script context, and that
returning a protected error table gives the bare handler error.
[Handler reply conversions][from-redis] · [EVAL return conversions][to-redis] · [Raised error handling][lua-run]

## Checked properties and probes

`eval_agrees` replays the reached calls in the core and recovers their IDs,
raw replies and entire final store. The IDs are local to an EVAL. `legal_eval_iff`
places that whole sequence between the prefix and suffix of any legal outer
schedule using `State.Atomic`. The outer log has only one EVAL slot. The
error-control theorems characterize the store and continuation at the failing
call site. `eval_raised_prefix` recovers the entire final store by replaying
the calls before the terminal error. `two_sets_atomic` exhibits one successful
outer transition updating two distinct keys.
[Definitions](../../../../Silmaril/Servers/Redis/Script/Defs.lean) · [Theorems](../../../../Silmaril/Servers/Redis/Script/Thms.lean)

The probe contains the Lua snippets and names the corresponding Lean checks.
The cases cover two writes followed by a read, list push/pop and multi-key
syntax via repeated-key deletion, matching raising and protected error paths,
an early return in the explicit error branch, a returned error table, a missing
read versus `nil`, and binary arguments used as keys. Follow-up commands
observe the state after each EVAL. The probe checks the typed reply framing for
these observations, and the Lean proof concerns the decoded abstract actions.
[Lean checks](../../../../Silmaril/Servers/Redis/Script/Checks.lean) · [Probe](check_atomic_script.py)

```sh
lake build --wfail +Silmaril.Servers.Redis.Script.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Script.Checks'
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/experimental/check_atomic_script.py --source /tmp/redis-8.12.0 --live
```

Outside the slice are Lua parsing and the general VM, malformed invocations and
other command forms, EVALSHA and the script cache, Functions, script flags,
ACLs and cluster routing, expiration and time, replication, resource limits,
timeout and kill, protocol negotiation and general wire semantics. The live
examples provide empirical evidence for the mapped snippets. The theorems
apply to the decoded fragment. Full Lua correspondence and Redis conformance
remain open.

[eval-split]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/eval.c#L563-L637
[lua-array]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script_lua.c#L1541-L1552
[script-db]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script.c#L266-L270
[standalone]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script.c#L480-L488
[lua-api]: https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/develop/programmability/lua-api.md
[call-mode]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script_lua.c#L879-L1023
[script-call]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script.c#L622-L685
[upstream-tests]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/scripting.tcl#L163-L259
[upstream-wrongtype]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/scripting.tcl#L391-L398
[from-redis]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script_lua.c#L223-L319
[to-redis]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script_lua.c#L582-L644
[lua-run]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/script_lua.c#L1677-L1738

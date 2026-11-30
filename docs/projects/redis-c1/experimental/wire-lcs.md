# Bounded LCS wire replay and clean EXEC

The cumulative Redis OSS 8.12.0 profile adds the six decoded forms below to
the shared logical store, with inline and positive RESP2 multibulk requests.
It builds on the [PFADD profile](wire-hyperloglog.md) and the
[sequential LCS model](../lcs.md). The server profile is Linux amd64,
standalone primary, database 0, with dense bitmaps and expiry disabled in
the model.

| Admitted form | Exact logical success |
| --- | --- |
| `LCS left right` | Bulk string of the selected subsequence |
| `LCS left right LEN` | Integer byte length of that subsequence |
| `LCS left right IDX` | Ordered inclusive span pairs and full length |
| `LCS left right IDX WITHMATCHLEN` | Each span also carries its width |
| `LCS left right IDX MINMATCHLEN min` | Span pairs filtered by the threshold |
| `LCS left right IDX WITHMATCHLEN MINMATCHLEN min` | Filtered pairs with widths |

The IDX options can appear in any order, with `min` directly after
`MINMATCHLEN`. This gives 13 option orderings across six modeled forms.
Admitted argv has 3–7 tokens including the command and keys. The command
name uses whole-token ASCII folding. The option keywords use ASCII folding
through the first NUL, matching the handler's C-string comparison. Keys are
opaque byte strings. The full numeric operand follows the C-locale
`string2ll` rules. Its valid spellings are `0` and signed 64-bit decimal
without a plus sign, redundant leading zero, or negative zero. Whitespace,
NUL suffixes, other nondigits and overflow give the integer handler error
in an otherwise admitted invocation. Redis clamps negative results to 0.
A threshold can remove every span while retaining the original total.

The adapter uses the existing logical reply constructors for
`[bulk("matches"), array(spans), bulk("len"), integer(length)]`. Each span
has a two-integer range per input and an optional third integer for width.
The proof of injectivity covers the named fields, span order, orientations,
width presence and the full length. The model includes the five typed LCS
errors shown below. The Python reader compares RESP2 observations in the
live fixtures. The profile proves logical reply agreement with the typed
model.

| Typed error | Redis message after `ERR` |
| --- | --- |
| `nonStringKey` | The specified keys must contain string values |
| `invalidMinMatchLen` | value is not an integer or out of range |
| `stringTooLong` | String too long for LCS |
| `workspaceSizeOverflow` | Insufficient memory, failed allocating transient memory for LCS |
| `workspaceExceedsLimit` | Insufficient memory, transient memory for LCS exceeds proto-max-bulk-len |

The handler reads both keys before numeric validation. A missing key supplies
empty bytes. A present non-string gives the command-specific error even
when the numeric token is invalid. Operand validation precedes the workspace
guards. The slot theorem applies this order against the store at that FIFO
position and passes that entire store to the suffix. The replay theorems
preserve original invocation metadata, exact logical replies, complete stores
and original queued frame IDs. The one-frame theorem preserves the suffix
also when argv is rejected.

[Argv](../../../../Silmaril/Servers/Redis/LcsArgv/Thms.lean) ·
[Unbatched replay](../../../../Silmaril/Servers/Redis/WireHistory/Lcs/Thms.lean) ·
[Clean EXEC](../../../../Silmaril/Servers/Redis/WireExec/Lcs/Thms.lean)

## Resource envelope and exclusions

The same `Data.Lcs.Config` supplies `proto-max-bulk-len` to every multibulk
frame and to the LCS workspace and inherited store handlers. The inclusive
range is 1 MiB–16 GiB. The previous profiles retain default 512 MiB request
framing. The multibulk reader requires canonical positive counts bounded by
`INT_MAX`, canonical nonnegative bulk lengths at or below the configured
cap, and CRLF. The inline reader keeps its 65,536-octet bound before LF,
including any CR. Raw inline bytes are non-NUL ASCII. Quoting and escapes
carry binary arguments.

LCS requires input lengths below 2³² − 2, then checks LP64 allocation-size
overflow and the inclusive workspace cap of
`4 * (leftLen + 1) * (rightLen + 1)` bytes. An accepted workspace has at most
2³² cells, so the largest linearized index fits in 32 bits. Actual allocation
success within those guards is assumed. Allocator failure and query-buffer
limits are outside the profile.

Arity below three is an argv rejection. Duplicate flags or operands, simultaneous
LEN and IDX, missing operands, unknown options, and IDX modifiers without IDX
are outside the grammar. Redis may queue or execute some of these excluded
requests. NUL-suffixed command names are also excluded. The pinned command
table hashes the whole SDS and compares with `strcasecmp`, so bucket
placement can affect a suffixed name. The profile also excludes score parsing,
expiry, WATCH, dirty EXEC, RESP3, reply serialization, transport, VM, ACL,
replication and persistence. Inherited PFADD retains its
[corrupt-sparse boundary](wire-hyperloglog.md#handler-and-replay).
The Lean proofs concern model agreement. Upstream C refinement remains unproved.

## Coverage for the cumulative profile

| Count | Total | Counting unit |
| --- | ---: | --- |
| First byte routes added | 1 | LCS command name |
| Argv forms added | 6 | Mode and optional operand/width combinations, independent of spelling or ordering |
| Raw argv names | 121 | 109 used by clean EXEC including controls, and 12 outside the cumulative replay router |
| Unbatched names | 107 | Distinct data-command names across the cumulative router |
| Clean EXEC names | 109 | Unbatched names plus MULTI and EXEC |
| Cumulative typed entries | 111 | 107 argv-routed and 4 typed-only score-bearing sorted-set entries |
| Sequential store model | 14 shards, 111 entries, 138 forms | Includes the six previously decoded LCS forms |
| Visible standalone-core formal inventory | 148 of 468 | Inventory entries with a formal model at any layer, including registered subcommands |

The four typed-only entries are ZADD, ZCOUNT, ZMSCORE and ZSCORE. The
sequential and inventory totals predate this wire increment. The
[PFADD snapshot](wire-hyperloglog.md#bounds-and-coverage) gives the preceding
wire totals.

## Verification

The kernel witness combines seven inline and multibulk data frames under
both replay paths. ARSET makes LCS return its non-string error in its original
slot. The same invalid operand on string keys gives the integer error.
Two identical PFADD requests with nonconsecutive frame IDs return 1 and 0.
IDX with a threshold returns one width-bearing span and full length 5.
Later LCS reads the exact 21-byte HLL string. The witness proves the entire
final store and original queued IDs, and checks bulk headers and workspace
bounds at both configured endpoints.

The pinned differential runs 56 data frames per encoding at each endpoint.
It checks each sequential reply and full store, the 56-reply pipeline and
the 56-slot clean EXEC with its acknowledgments and final store. It covers
all 13 option orderings, binary keys and values, ties, missing keys, signed
endpoints and rejected numeric spellings, plus 11 excluded argv cases.
Extra probes exercise exact and above-limit workspace sizes at 1 MiB and
operand precedence in both encodings. The 16 GiB configuration runs the
same fixture and accepts both of those workspace sizes. The live framing
probes check the inclusive inline prefix, a complete 1 MiB bulk and
over-limit declarations at both settings. The 16 GiB inclusive header and
the 16 GiB workspace edge are checked in Lean with declared sizes and
arithmetic.

```sh
targets='+Silmaril.Servers.Redis.WireExec.Lcs.Checks +Silmaril.Servers.Redis.WireExec.HyperLogLog.Checks +Silmaril.Servers.Redis.Data.Lcs.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireLcsAxioms.lean
python3 -B tests/servers/redis-data/check_wire_lcs.py
```

[Kernel witnesses](../../../../Silmaril/Servers/Redis/WireExec/Lcs/Checks.lean) ·
[Axiom reports](../../../../tests/servers/redis-data/WireLcsAxioms.lean) ·
[Lean fixture](../../../../tests/servers/redis-data/WireLcsDifferential.lean) ·
[Live comparison](../../../../tests/servers/redis-data/check_wire_lcs.py)

## Source pin

[Redis OSS 8.12.0 source at 215f2e33da9d](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2).
The [runtime digest](../reference.json) identifies the linux/amd64 fixture.

| Source | SHA-256 |
| --- | --- |
| [`src/t_string.c`, LCS handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L1432-L1646) | `fb94b8503fd95ae378108701d14a7099b14d5a70f62350f8402b52b8c33fe5e9` |
| [`src/commands/lcs.json`, registry](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/lcs.json) | `044407bb52edf35b9c55f6466db97df79fe37afe2acb0df242b1d27af0e48e7d` |
| [`src/object.c`, numeric conversion dispatch](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1229-L1277) | `b4e376746ce9ee20ef74022226b3a947117b7a401afa502911f5b25a2be14268` |
| [`src/util.c`, `string2ll`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487-L552) | `6d86a19f0311ce76e07f30ef6d683132d9aa11e74a40e68542649ed39bc365c4` |
| [`src/networking.c`, bulk request reader](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3509-L3522) | `e73f1a34accc75529526d7287d2877ed7c2f71d4d14fede6adc0261144201f9c` |
| [`src/config.c`, bulk cap](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4385) | `bf63952777c693589acb43897bf2ed35f3c652acb1012ae815b804fef3246dff` |
| [`src/server.c`, command table](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L662-L673) | `7f30ba83792e79bbb7d76a493cb33e8b4fcaa60b20add9ae5b23d7cb074fdd9e` |

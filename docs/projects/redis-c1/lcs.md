# Redis OSS 8.12.0 LCS

This experimental standalone-primary slice runs decoded LCS commands on the
shared `Data.Store`. It observes the logical reply and the entire pre/post
store. It models one logical database on Linux amd64 without expiry, eviction
or concurrent mutation. A missing key supplies empty bytes, including when
both keys are missing. Any present non-string key causes LCS's specific
`ERR The specified keys must contain string values` before option-operand
validation. Stored strings are byte lists, including empty strings, NULs and
non-UTF-8 bytes. Integer-encoded Redis strings are observed as their decoded
string bytes.

| Decoded form | Logical success reply |
| --- | --- |
| `LCS key1 key2` | The selected longest common subsequence as a bulk string |
| `LCS key1 key2 LEN` | Its byte length |
| `LCS key1 key2 IDX` with either or both of `MINMATCHLEN min` and `WITHMATCHLEN` | Ordered match spans and the full LCS length |

The model fills rows of the prefix recurrence, retaining the selected alignment
at each cell. When final bytes match it takes the diagonal. Otherwise it drops
the first input's final byte only when that gives a strictly longer result.
It drops the second input's final byte on a tie. For example, `ab` against
`ba` returns `b`, and exchanging the arguments returns `a`. The model
has one reply for each decoded request and store. It follows the tie policy
read from the pinned source, with empirical conformance on the probe suite.

Each IDX span describes a run contiguous in both inputs. Endpoints are
zero-based and inclusive. Spans are emitted in descending order, so each
following span ends before the preceding span starts in both inputs. Each pair has equal positive
width, and `WITHMATCHLEN` includes that width. `MINMATCHLEN` retains runs at
least that long. Zero and negative signed values retain every run.
A positive threshold can remove every run while leaving the full length
unchanged. The operand represents a canonical decimal integer, with
overflow beyond signed 64-bit modeled as `ERR value is not an integer or out of range`.

The Lean theorems check exact store equality on every atomic step, equivalence
of the row computation to its deterministic recurrence, witness validity
against `List.Sublist` and maximality over all common subsequences, agreement
of base and LEN replies, and the IDX bounds, order, widths and full length.
The sum of the reported widths is bounded by the full length and equals it
when the threshold is at most one. The row computation retains Lean witnesses and its heap use and running
time are outside the runtime comparison.

## Runtime envelope

The source rejects either byte length at or above `2^32 - 2`. It needs
`4 * (leftLen + 1) * (rightLen + 1)` transient bytes for the C length table.
The model first checks the LP64 allocation-size guard, then the inclusive
`proto-max-bulk-len` cap. The profile takes values from 1 MiB through
`4 * 2^32` bytes, including Redis's 512 MiB default. Within that profile,
an accepted table has at most `2^32` cells. Its highest linearized index fits
the source's unsigned 32-bit index arithmetic. The guard is a runtime
profile boundary for this slice. Real allocation success after the guards
is assumed, and allocator failure is outside the model. The length and
arithmetic-overflow guards have kernel examples using lengths directly.
The capped allocation path is also tested against the pinned Redis image.

The command is already decoded. Raw arity and syntax errors, option token
case and ordering, duplicate flags and operands, simultaneous LEN and IDX,
and flags ignored outside IDX mode are outside the slice. The same applies
to admission, RESP encoding, lookup metadata, ACL, transactions, replication,
and cluster routing. Upstream implementation refinement is unproved.

The [bounded LCS wire profile](experimental/wire-lcs.md) adds byte argv,
framing, shared histories and clean EXEC for these decoded forms.

## Sources and checks

| Pinned artifact | SHA-256 |
| --- | --- |
| [Handler, `lcsCommand`][handler] | `fb94b8503fd95ae378108701d14a7099b14d5a70f62350f8402b52b8c33fe5e9` |
| [Command registry][registry] | `044407bb52edf35b9c55f6466db97df79fe37afe2acb0df242b1d27af0e48e7d` |
| [Upstream string tests, LCS cases][tests] | `19c0e08486b7122eaa7e0c7df8f438ee75f52a36f8e5d09ebed6e1300567773c` |
| [Command documentation][docs] | `07703f8afad7f5047aec443334568a1624d523138aa6af0841fe424310b69d73` |

The live replay compares exact RESP2 replies, every fixture key and the
total key count after each step. It runs at a one-MiB cap against the image
in [reference.json](reference.json). The static reconciliation links six
form records in the [LCS shard](data-bindings-lcs.toml) to the shared-strings
batch and marks their upstream refinement unproved.

```sh
targets='+Silmaril.Servers.Redis.Data.Lcs.Checks +Silmaril.Servers.Redis.Trace.Thms'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
python3 -B tests/servers/redis-data/check_lcs.py
python3 -B docs/projects/redis-c1/experimental/reconcile_sequential.py --ref HEAD
```

[handler]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L1432-L1646
[registry]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/lcs.json
[tests]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/string.tcl#L869-L891
[docs]: https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/commands/lcs.md

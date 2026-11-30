# Redis C1 nonblocking list argv

This experimental module takes decoded byte arguments at a fresh request boundary in the
standalone 64-bit Redis OSS 8.12.0 profile. The coverage shard records all 18 pinned
nonblocking list command names, including both arities of LPOP and RPOP. LPUSH and single-argument
LPOP use the foundation constructors of `Data.Lists.Request`. The other forms use the list
constructors. Keys, elements and pivots are arbitrary byte strings, including empty strings,
NUL and non-UTF-8 bytes.
[Coverage shard](list-argv-coverage.toml) · [Typed list bindings](../data-bindings-lists.toml) ·
[Pinned release and image](../reference.json)

## Lexical and structural profile

Decimal operands are exactly `0`, `[1-9][0-9]*`, or `-[1-9][0-9]*` in ASCII, with a
maximum of 20 bytes and value in the signed LP64 interval
`[-9223372036854775808, 9223372036854775807]`. Empty operands, a plus sign, redundant leading
zeroes, negative zero, whitespace, fractional or exponential spelling, non-ASCII digits,
embedded NUL and overflow fail conversion. The command and option keywords use whole-token
ASCII case folding. The parser preserves the original bytes of keys and data.
[`string2ll`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487-L550) ·
[`LONG_STR_SIZE`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.h#L31)

| Operand | Additional restrictions |
| --- | --- |
| LINDEX/LSET index, LRANGE/LTRIM start and stop | Full signed LP64 interval |
| LREM count | `[-9223372036854775807, 9223372036854775807]` |
| LPOS RANK | Same as LREM, excluding zero |
| LPOS COUNT and MAXLEN, LPOP/RPOP count | `[0, 9223372036854775807]` |
| LMPOP numkeys, LMPOP COUNT, LMOVEM COUNT or EXACTLY | `[1, 9223372036854775807]` |

- LPOS allows any sequence of RANK, COUNT and MAXLEN pairs, with repeats and arbitrary ordering.
  Validation stops at the first bad pair. The typed handler applies the last occurrence of each
  option after validation succeeds.
- LMPOP uses exactly the declared nonempty key prefix, then one direction and either no options
  or one COUNT pair. A key may itself spell a direction or an option. Duplicate keys retain their
  positions.
- LMOVEM takes two directions and either no trailer or exactly three tokens. Both COUNT and
  EXACTLY require a count and an explicit OBO or BULK keyword. LINSERT takes BEFORE or AFTER,
  and LMOVE takes two LEFT or RIGHT directions.

The full forms are recorded in the shard. The pinned source defines the argv shapes and the
numeric guards in the handlers.
[List coverage shard](list-argv-coverage.toml) ·
[Command metadata](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands) ·
[List handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c) ·
[Integer conversion and range helpers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1267-L1316)

## Rejections and precedence

The decoder reports missing or unsupported command names, wrong command arity, syntax errors
in options or directions, integer conversion failures, field range failures, and zero rank as
typed reasons. Fixed arities and minimum arities are checked before operands. LPOP and RPOP also
check their at-most-one-count arity before parsing a count. LRANGE and LTRIM parse start before
stop. LINSERT checks its placement before dispatch. LPOS checks a tag with a following operand,
then validates the number before examining later pairs. LMPOP checks arity, numkeys, the
direction at the declared position, and then any COUNT keyword and value. An invalid first
COUNT still wins over trailing extra tokens. LMOVEM checks both directions before the trailer,
then its width, selector, count and order, in that order.
[Server arity check](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4669-L4678) ·
[Pinned list handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c)

The pinned server reports the following integer errors. The decoder distinguishes lexical
conversion failures from field range failures even when Redis uses the same text for both.
The pinned RESP2 probes assert representative exact server texts.

| Operand and failure | Redis error text after `ERR ` |
| --- | --- |
| Index, LREM or LPOS RANK conversion failure | `value is not an integer or out of range` |
| LREM or LPOS RANK receives LONG_MIN | `value is out of range, value must between -9223372036854775807 and 9223372036854775807` |
| LPOS RANK receives zero | `RANK can't be zero` followed by usage text |
| LPOS COUNT conversion or range failure | `COUNT can't be negative` |
| LPOS MAXLEN conversion or range failure | `MAXLEN can't be negative` |
| LPOP/RPOP count conversion or range failure | `value is out of range, must be positive` |
| LMPOP numkeys conversion or range failure | `numkeys should be greater than 0` |
| LMPOP/LMOVEM count conversion or range failure | `count should be greater than 0` |

The following limits apply to comparisons with the server.

- Parsing has no store parameter. Redis checks LINDEX and LSET key existence and type before
  converting an index. For example, a malformed index with a missing key can yield null for
  LINDEX or `no such key` for LSET on the server. This decoder rejects malformed and overflowing
  indices before dispatch regardless of the key. Valid index conversions go to the typed handler.
- Redis's C-string comparisons for options and directions can accept a keyword followed by NUL
  and more bytes. The whole-token grammar excludes those spellings. The probes include
  `LPOS ... COUNT\0suffix 0`.
- Empty argv is a decoder rejection. Unknown commands within this module include every non-list
  command. Server dispatch, unknown-command diagnostic formatting, ACLs, cluster routing,
  resource limits and errors caused by implementation representation limits are outside the
  profile. LMPOP's prefix arithmetic uses mathematical lengths. Its server comparison assumes
  the argument count and computed argv indices fit the server's representations.
- `Wire` retains its own limits, including the 65,536-octet inline prefix cap and restrictions on raw
  inline bytes, plus positive canonical RESP arrays of non-null bulk strings (at most
  2,147,483,647 arguments and 512 MiB per bulk). Its documented framing exclusions apply here.
- BLPOP, BRPOP, BRPOPLPUSH, BLMOVE, BLMPOP and BLMOVEM are outside the profile, together with
  sockets and receive state, blocking, transactions, and reply encoding. The test harness uses
  RESP2 to sample Redis. The Lean model observes typed replies and the logical store.

[Wire evidence](../wire-evidence.json) ·
[LINDEX and LSET source](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c#L621-L659)

## Verification contract

`signed_iff` connects the executable signed conversion to the decimal grammar. `decode_iff`
connects the decoder to the structural argv grammar and typed request. `driveFrame_executed_iff`
characterizes accepted framed bytes by a grammatical Wire prefix, its argv derivation, the
exact suffix and the existing typed atomic relation. `driveFrame_rejected_iff` preserves
the store and consumes only the complete rejected frame. `driveFrame_blocked` preserves the
store and entire input on framing failure. The theorems relate Lean definitions. The Redis
probes check sampled replies and store observations empirically.
[Theorems](../../../../Silmaril/Servers/Redis/ListArgv/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Servers/Redis/ListArgv/Checks.lean) ·
[Pinned probes](../../../../tests/servers/redis-data/check_list_argv.py)

```sh
lake build --wfail +Silmaril.Servers.Redis.ListArgv.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.ListArgv.Checks +Silmaril.Servers.Redis.Data.Lists.Checks +Silmaril.Servers.Redis.Wire.Checks +Silmaril.Servers.Redis.Driver.Checks'
python3 -B tests/servers/redis-data/check_list_argv.py
```

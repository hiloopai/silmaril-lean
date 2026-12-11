# Prepared rollback input

[`prepare?`](Defs.lean) takes only an immutable source, a sector size
and a nonce. It calls `Undo.encode?` once. Refusal yields no input.
On success the private constructor stores the arguments, journal and
proof of the encoder equation required by [Activation](../Activation/Thms.lean).
`prepare_args` and `prepare_map` specify the arguments and result.
[`source_unique`](Thms.lean) uses exact playback to rule out one
journal belonging to two different sources, even across sectors or nonces.

## Controller boundary

`run` accepts one `Input`, observations and a pure stateful callback.
There is no separate comparison buffer or undo argument. The callback
receives the same input for each request from the unchanged
[rollback schedule](../../../../../Formats/Sqlite/Vacuum/Rollback/Defs.lean).

At `checkSource`, `perform` requires both a positive acknowledgement
and equality of the observed pre-call database with the prepared source.
Every other reply and every post-call state passes through unchanged.
`run_locked` proves that after an acknowledged lock, a match gives
exactly the raw run. A mismatch stops at comparison before creation,
even if the host answers yes. A negative reply can follow an effect.

`activated` and `restored` supply the encoder premise from the input.
They still require the [host effects](../Activation/Defs.lean), successful
staging and acknowledged activation. The observations must describe
the actual locked files. The callback can ignore its input, so the
body, first-byte write and preservation of the stored bytes remain
external obligations. Playback also requires intact observed undo and
successful abstract operations.

Preparation grants no database integrity or candidate approval. This
wrapper has no live caller. The raw controller still accepts arbitrary
callbacks. No recovery, pager or durability guarantee follows.

## Pure regression checks

```sh
lake build --wfail +Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Checks
```

[Checks](Checks.lean) prepares two 512-byte images differing only in
`user_version` with equal page checksums. It tests a change during lock
acquisition, full success, and a negative reply at every scheduled
operation, including after a complete activation effect. Empty input
and an invalid sector are refused. These checks use no files.

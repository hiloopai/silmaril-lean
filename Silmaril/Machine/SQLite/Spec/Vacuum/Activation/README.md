# Binding an activated undo journal to the checked source

The [DELETE controller](../../../../../Formats/Sqlite/Vacuum/Rollback/Defs.lean)
sends operation names and receives Boolean replies. Neither the comparison
buffer nor the supplied journal crosses that interface.

## The missing premise

Under the [host effects](Defs.lean), successful staging and a positive
activation reply, [`provenance_iff`](Thms.lean) proves for nonempty
supplied undo that the activated journal encodes the locked database
**if and only if** the two immutable inputs satisfy

```lean
Undo.encode? source sector nonce = some undo
```

For this sector and nonce the equation is both necessary and sufficient.
`activated` derives nonemptiness from the encoder and establishes the
exact bytes at the activation boundary. A lock, a successful comparison
or a valid checksum cannot establish the equation.

## Where the proof applies

`activation_cut` specializes `Rollback.run_split` to a stateful callback
over arbitrary host state. It describes the existing controller even
when the host effects below are absent.

| Boundary | What the proof uses |
|---|---|
| Activation requested | All six staging operations returned true. Under `Effects`, exclusion covers the same files, the locked database equals the expected source and stays unchanged, and the journal is the supplied undo with its first byte cleared. Both staging syncs preserve those bytes. |
| Activation acknowledged | The host overwrote only byte zero with the supplied first byte. `activation_bytes` reassembles the journal. The next request is `syncActive`. |
| Activation unacknowledged | `failed_activation` returns the post-call host state and the `inspectJournal` failure class. No subsequent operation runs. The journal bytes are unconstrained. |
| Later abstract playback | `restored` requires the observed journal to equal the activated bytes and the [pure playback](../Playback/Thms.lean) on the working image to return the result. That result equals the database at the locked comparison. |

The host laws apply only to positive replies. They assume truthful
comparison, stable file identities and exclusion, full body installation
and the stated byte effects. They describe visible bytes. They do not
prove durable sync, retention of the journal after activation, lock
implementation or successful host recovery. No pager equivalence,
live publication or power-loss guarantee follows.

## Disposable controls

```sh
lake build --wfail +Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Thms
python3 -I tests/formats/sqlite-vacuum-undo/check.py --unix
```

The [scratch backend](../../../../../../tests/formats/sqlite-vacuum-undo/check.py)
checks the staged bytes under lock and inspects the activation effect
before replying. At each of the three [fixture geometries](../Playback/README.md)
a stale source stops at comparison, before creation. Returning a negative
activation reply before the write or after zero progress leaves inactive
undo. Reporting failure after the full write leaves active undo. All three
stop before the controller requests a database write.

A separate trial supplies intact undo for version 73 while the locked
and expected source has version 72. Only byte 63 differs. All replies
through activation are positive. The test stops at `syncActive` before
any database write. After lock release [SQLite 3.54.1](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
replays version 73 and reports `ok` from `integrity_check`. This finite
counterexample deliberately violates the input binding. The controller
has no observation that could detect it.

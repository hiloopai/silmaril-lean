# Offline VACUUM undo playback

[Playback.run_encode](Thms.lean) proves, for every working image,

```lean
encode? source sector nonce = some journal →
  run? journal working = some source
```

The [pure model](Defs.lean) receives only journal and working bytes.
It reads the original geometry using `File.View.be?`, checks the active
single-segment header against `Undo.header`, the exact length and the
zero trailer. It reads each page number and checksum at the original
record stride. It requires consecutive numbers and recomputes
`Undo.checksum` on the full payload. Its fixed format is specific to
the [offline encoder](../../../../../Formats/Sqlite/Vacuum/Undo/README.md).

## Why reconstruction is exact

`Undo.encode_layout` establishes each numbered record's original bytes.
`run_layout` derives successful header and record reads and checks from
that layout. There is no additional parser-success premise. Matching
checksums alone cannot identify the source.

The model uses [SqliteVfs.resize and overwrite](../../../../SqliteVfs/Defs.lean)
directly. It preserves the working prefix and truncates or zero-extends
to the original count times the original page size. `records_prefix`
proves that after the first `k` records the result is the first `k`
source pages followed by the remaining initial bytes. At the original
count, the resized suffix is empty. This includes page one and all
reserved bytes. The working header, length and target page size need
no assumptions. This module lives in Machine so it can use both the
Formats encoder and the abstract VFS byte operations.

## Boundaries and controls

The premise identifies the intact output of a successful encoder call
on the given source. The model assumes complete in-memory reads and
the specified resize and overwrite effects. It has no locks, partial
I/O, journal deletion, cache, crash detection or decision to recover.
It does not establish that a file contains these bytes, that SQLite
will start or finish playback, or that any operation is durable.

```sh
lake build --wfail +Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Thms
python3 -I tests/formats/sqlite-vacuum-undo/check.py
```

The [test](../../../../../../tests/formats/sqlite-vacuum-undo/check.py)
uses the encoder controls and a read-only model driver. In each of
three geometries it checks the same five starting images against
the exact source, independently with the model and with
[SQLite 3.54.1](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
Page sizes change from 512 to 1024 and from 4096 to 512, or stay at
65536. Model-only controls cover an empty working image, inactive
header, missing trailer byte and duplicate page number.

Both the model and stock SQLite reproduce a changed first-page
`user_version` after an unsampled bit flip. For a sampled flip the
model returns `none`. In these trials SQLite stops before writing a
database page, removes the journal and reports `ok` on the unchanged
database. The model does not specify SQLite's behavior on damaged
journals. No pager equivalence or power-loss guarantee follows.

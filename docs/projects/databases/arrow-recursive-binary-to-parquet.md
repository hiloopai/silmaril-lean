# Strict recursive Binary IPC to checked Parquet Physical Tree

`Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.convert`
admits one strict uncompressed little-endian Arrow V5 IPC stream and emits a
checked canonical Parquet Physical Tree file. The profile covers Struct and
LIST over ordinary Binary with signed 32-bit offsets, Boolean, and signed
Int32 and Int64. The sink uses unannotated opaque BYTE_ARRAY, BOOLEAN, INT32
and INT64 with one unindexed UNCOMPRESSED PLAIN V1 data page per leaf per
group, with optional page CRC.
[IPC reader](arrow-recursive-binary-stream.md) · [Physical writer](parquet-recursive-physical-writer.md)

The optional positional selection defaults to identity. The writer receives
the selected declarations in order, with their names and nullability. Each
IPC RecordBatch supplies one Parquet row group with its explicit row count,
including a zero-row batch. A schema-only stream emits a schema-only file.
Defined Binary cells carry their exact visible octets, including embedded
zero and non-UTF-8 bytes. Null cells, present empty Binary values, null LISTs
and present empty LISTs remain distinct.
Values hidden by physical validity or an absent ancestor do not enter the
Parquet pages.

The source validates all fields and reaches exact EOS before target
admission, even when the projection omits a failed field. An opening failure
keeps the native source cause. A reached failure keeps its native cause,
batch ordinal, byte offset and exact selected prefix. The target still
requires a nonempty root, distinct names among siblings and canonical LIST
child names. A zero-width selection returns `.writer (.schema .emptyRoot)`.
Repeated names and noncanonical LIST child names retain the planner's typed
path errors. A projection can omit a noncanonical field after it has passed
source validation.

The bridge selects positions directly from the checked IPC rows. It indexes
each row once and preserves the original batch boundaries. After exact EOS,
the writer's group and total row limits run on the original counts before
projection and Parquet row construction. The remaining writer checks run in
their usual order.

`convert_events` reopens the emitted bytes with the checked Parquet Events
reader and proves equality of the ordered declaration and the translated
batch observations through EOS. Each observation includes the row count.
The theorem retains the projected IPC wire certificate, which relates each
batch to its original frame. `convert_exact_eos` identifies the source
terminal envelope at the exact end of the carrier. `convert_writer_error`
requires the same complete source admission. The laws are conditional on
admission under the supplied source and sink limits.
[Public theorem header](../../../Silmaril/Formats/Parquet/RecursiveSchema/Tree/Physical/Writer/FromIpc/Thms.lean)

## Verification

~~~sh
targets='+Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Thms +Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.FromIpc.Thms parquet-physical-writer-regression'
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/arrow-recursive-binary-to-parquet-oracle/Axioms.lean
python3.13 scripts/arrow-recursive-binary-to-parquet-oracle/check.py
python3.13 scripts/arrow-recursive-binary-stream-oracle/check.py
python3.13 scripts/parquet-recursive-physical-writer-oracle/check.py
python3.13 scripts/parquet-recursive-physical-to-ipc-oracle/check.py
python3.13 scripts/parquet-recursive-mixed-from-ipc-oracle/check.py
~~~

The oracle uses CPython 3.13.5, PyArrow 26.0.1 and Thrift 0.25.0. It
fingerprints the IPC and Parquet carriers and compares projected schemas,
visible rows and group counts with PyArrow. Independent FlatBuffers and
Compact Thrift wire readers check the hidden windows, original nodes,
repetition and definition levels, PLAIN length words, binary octets and
page CRCs. The typed controls cover late offset and body errors, strict EOS,
unsupported compression, target schema and resource limits, and signed
and mixed predecessor refusals.
[Oracle](../../../scripts/arrow-recursive-binary-to-parquet-oracle/check.py) · [Fixture hashes](../../../scripts/arrow-recursive-binary-to-parquet-oracle/fixtures.json)

The scaling regression runs one-column Binary inputs of 1,024 through 8,192
rows and a 512-group input with empty groups between two populated groups.
It compares admitted bytes with strict decode followed by the same writer,
checks the exact zero-group refusal, and checks that missing EOS on the largest
batch retains the exact prefix for identity and zero-width projections.
On the eightfold increase in rows, both admitted and refused conversions
must stay within a sixteenfold increase in Lean's small-allocation count.
The driver also reports elapsed times.

~~~sh
(ulimit -s 8192 && python3.13 scripts/arrow-recursive-binary-to-parquet-oracle/check.py --scaling-only)
~~~

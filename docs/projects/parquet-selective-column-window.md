# Prepared selective Parquet column windows

`FlatColumn.Window.Selective.prepare` checks one bound flat column in one
original row group on immutable snapshot bytes. It completes the original
uncompressed column reader with the caller's exact page policy, callback
and limits. Preparation then reframes that same chunk and runs the
OffsetIndex location matcher on locations derived from its original data
frames. The derived partition covers the group in order. The matcher
checks page kinds, positive counts, V2 flat row shape, exact frame extents
and the footer row total. The footer's advertised OffsetIndex plays no
role on this path. The plan retains original frames and metadata and
releases the decoded slots.

The executable `Utf8.Window.prepare` specializes the plan to the existing
annotated STRING binding and uncompressed PLAIN V1/V2 reader. It checks
strict UTF-8 on all pages, including pages outside any later request. An
invalid value reports its original group, column, page ordinal and byte
offset, together with its page-local slot. The generic plan also uses the
existing signed Int32 decoder. Both support required and optional leaves.

`Prepared.read` takes ordered half-open group-relative windows. Each
request uses the selected column's own page cuts. It decodes its
intersecting bodies in original order, clips their nullable slots and
concatenates them. The result records the original ordinal after each
successful body callback. Repeated windows charge and decode their
intersections again. Empty in-group windows return empty slots and zero
decodes.

The request cap defaults to 1,024. The repeat-query work cap defaults to
67,108,864 accounting units and covers all windows in a single call.
Planning charges the number of windows times one plus the original page
count. Each scheduled body charges one plus its declared slots, physical
bytes and uncompressed bytes. Both admission checks precede body
callbacks. Original reader limits govern preparation and every rerun
uses the admitted callback on the exact original bytes.

`Prepared.source_frames` identifies the original ordered frames and
partition. `Prepared.read_exact` proves that the successful slot results
equal the shared slices of the complete read under the admitted callback
and that successful callback ordinals follow the selected pieces.
`prepare_sourceError` preserves full-read failures before geometry is
considered. Preparation pays the complete column decode and the header
walk. Repeat-query savings are body decodes on captured bytes.

This slice supplies the per-column prerequisite. The mixed Events
composition still needs a single typed certificate for ordered columns,
aggregate budgets across those columns, and a proof connecting the shared
filter/project outcome over the retained windows to the full mixed group.

[Generic plan](../../Silmaril/Formats/Parquet/FlatColumn/Window/Selective/Defs.lean) ·
[Lean laws](../../Silmaril/Formats/Parquet/FlatColumn/Window/Selective/Thms.lean) ·
[UTF-8 binding](../../Silmaril/Formats/Parquet/Plain/ByteArray/Utf8/Window/Defs.lean) ·
[Mixed window assembly](parquet-mixed-row-window.md)

## Reproduction

The test reuses the [pinned mixed V1 file](../../data/parquet-mixed-row-window/mixed-v1.parquet).
Signed page admission supplies `[4,8)`. The UTF-8 plan verifies four
original pages and decodes precisely pages 1 and 2. The Int32 plan
verifies three pages and decodes precisely page 1. Both compare to their
ordinary readers across the retained window. The native controls repeat
the window at an exact and one-under work cap, reject an out-of-group
request, and change a single byte inside the omitted UTF-8 page. The
ordinary reader and preparation both refuse the corrupt value. PyArrow
26.0.1 and Thrift 0.25.0 independently regenerate the original pin, check
its page cuts and read its rows. The oracle derives the corrupt byte's
position from the last UTF-8 page and confirms PyArrow's full validation
refuses the mutation. [Native controls](../../Silmaril/Formats/Parquet/FlatColumn/Window/Selective/Tests.lean) ·
[Independent oracle](../../scripts/parquet-mixed-row-window/Oracle.py)

```sh
lake build --wfail parquet-flat-scan-regression +Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Axioms
.lake/build/bin/parquet-flat-scan-regression
lake env leanchecker --fresh Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Thms
python3 -I scripts/parquet-mixed-row-window/Oracle.py
```

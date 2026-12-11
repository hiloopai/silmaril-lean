# Full page observations

`PageRead.Source.pages size src` returns a function from one-based numbers to
optional byte lists. Under `LawfulSource`, success requires a positive size and
number and exactly that many bytes. All successes across all widths agree on
absolute byte addresses, by `overlap`. A page-only source may decline requests.
`Consistent size r` is the weaker, single-width law. These laws describe one
immutable observation and carry no host, locking or crash guarantees.

Use `ByteSource.byte?` and `readExact?` before geometry is known. Offsets are
zero-based. Empty requests always succeed, even past the end. The low-priority
`ofByteSource` instance derives pages by reading every requested byte.
`equivalent_of_byte_eq` and `dense_hasCount` refer specifically to this derived
instance. A custom `Source` must supply its own `LawfulSource` proof.
`Extent` is optional. With `Dense`, exactly the offsets below the exposed
length are readable. `HasCount` describes an exact prefix of full pages.

| Source | Observation and extent |
| --- | --- |
| List UInt8, ByteArray, Formats.Bytes | Physical bytes. A partial last page is unreadable. |
| KBytes | Cached length and existing lookup. Agreement with the flattened bytes requires well-formed cached lengths. |
| Machine.Memory | Deterministic byte lookup, including holes. No finite extent is inferred. Exact reads equal the existing `readBytes?`. |
| File.View | Visible bytes only. Other `View.Ops` implementations opt in with `View.byteSource`. |
| File.Image | Full pages through `Image.page?` at the declared width only. Successful parsing establishes the **logical** count, which may exclude physical pages. |

[SQLite pages](https://www.sqlite.org/fileformat.html#pages) include the
reserved suffix and page one's database header. The adapter preserves the
existing packed page observation. Consumers needing usable prefixes or checked
b-tree structure still use the existing file and b-tree APIs.

`Equivalent size a b` compares both failure and returned bytes.
`Equiv.transport` applies to any function of the page observation. It cannot
recover representation metadata, hidden trailing pages, or a byte inside a
failed page. For derived sources, preservation of the partial byte reader is
necessary and sufficient for preservation at all widths, since width one
observes every address. Conversions involving permissions, uninitialized or
nondeterministic cells need separate policies and proofs.

Build the theorem headers and check the existing [stock SQLite fixtures](../../../Formats/Sqlite/BTree/Rowid/data/README.md) with

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.PageRead.Checks +Silmaril.Machine.Memory.PageRead.Thms
```

## Round trips

[Fixed-width criteria](RoundTrip/Thms.lean) apply to the derived byte sources.
At any positive width two dense sources have the same page observations
exactly when they have equal complete-page counts and agree throughout those
pages. If both lengths are multiples of the width, this recovers byte-reader
equality. For well-formed KBytes it recovers the existing byte equivalence.

[Memory criteria](../../../Machine/Memory/PageRead/RoundTrip/Thms.lean)
characterize exact reconstruction from a list or a well-formed KBytes tree.
The prefix must read back exactly and every later address must be absent.
For an explicitly determinized point, a successful read characterizes
singleton cells throughout the request. This loses the distinction between
an empty and a multi-valued cell.

```sh
lake build --wfail +Silmaril.Machine.Memory.PageRead.RoundTrip.Checks
```

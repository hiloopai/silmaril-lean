# Pinned DASL producer fixtures

This directory supplies standalone Clang and Lean fixtures and their version 1
producer schema. All commands run from the repository root unless shown inside
a subshell.

## Toolchain

On Debian 13 amd64, install the pinned LLVM packages, Python 3.11 or later, and
the test dependency `python3-jsonschema`.

```sh
apt-get install clang-19=1:19.1.7-3+b1 libclang-cpp19=1:19.1.7-3+b1 \
  libllvm19=1:19.1.7-3+b1 python3 python3-jsonschema curl zstd
```

Use the repository's `lean-toolchain`, currently
`leanprover/lean4:nightly-2026-11-05`, with `lean` on `PATH`. The standalone
Linux x86-64 release can also be installed as follows.

```sh
lean_dir=$(mktemp -d)
lean_release=lean-4.37.0-nightly-2026-11-05-linux
curl -fL -o "$lean_dir/$lean_release.tar.zst" \
  "https://github.com/leanprover/lean4-nightly/releases/download/nightly-2026-11-05/$lean_release.tar.zst"
(
  cd "$lean_dir"
  printf '%s  %s\n' \
    7726902321b0ea4c237397d1e7d4bb10172ed9d273bb713e89b5e544699db56f \
    "$lean_release.tar.zst" | sha256sum -c -
) && tar --zstd -xf "$lean_dir/$lean_release.tar.zst" -C "$lean_dir"
export PATH="$lean_dir/$lean_release/bin:$PATH"
```

The recipe checks the Debian package versions, Clang's version and effective
target, and Lean's version and commit before publishing outputs. References
[Debian LLVM 19 packages](https://deb.debian.org/debian/pool/main/l/llvm-toolchain-19/)
and [Lean nightly release](https://github.com/leanprover/lean4-nightly/releases/tag/nightly-2026-11-05).

## Generate and check

Each recipe takes a new output directory.

```sh
python3 tools/dasl-producers/produce.py fixtures /tmp/sil-fixtures
python3 tools/dasl-producers/produce.py ast /tmp/sil-ast --copies 512 --stable-ids
python3 tools/dasl-producers/check.py --large
```

The small checked-in sample is in [fixtures](fixtures). Its [manifest](fixtures/manifest.json)
records commands and exact output digests. For the small sample, source paths
are relative to this directory. For the large AST recipe, the generated source,
`packet-many.c`, sits beside the AST in the output directory.

`clang-ast.json` is verbatim Clang `-ast-dump=json` stdout with native UTF-8,
whitespace and lexemes. Clang emits process addresses for IDs and declaration
references. The AST recipe repeats the C fixture with unique top-level names and
a prototype and function body per group. At 512 groups the native AST is about
48 MiB. The optional `clang-ast-stable.json` replaces pointer strings in known
Clang ID fields in encounter order, preserving equality of references and all
other bytes. This second output supports bytewise reproducibility checks. Use
`clang-ast.json` when measuring or ingesting native output. LLVM describes the
JSON dumper and address representation in
[JSONNodeDumper.cpp](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/clang/lib/AST/JSONNodeDumper.cpp)
and [JSONNodeDumper.h](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/clang/include/clang/AST/JSONNodeDumper.h).

`clang-layout.txt` is verbatim Clang `-fdump-record-layouts-complete` stdout.
`clang-layout.json` is the versioned conversion of its three named C records.
Provenance includes the raw dump and source SHA-256, effective target, version
and full driver arguments. Record and field line numbers refer to the raw dump
(1-based, including blank lines). Record size and alignment are in bytes, and
field offsets are in bits from the start of the containing record. Bit widths
are null for ordinary fields and zero for zero-width separators. Unnamed
bitfields have null names. The offset conversion for `byte:lo-hi` uses
`8 * byte + lo` and the inclusive width `hi - lo + 1`.

The converter checks ordered names, type spellings and bit widths against the
native AST, and compares all offsets, sizes and alignments with Clang's
`-fdump-record-layouts-simple` output. A separate C compile checks target macros,
`sizeof`, `_Alignof`, and ordinary member offsets, including a nested member and
an array element. Version 1 covers the selected named C structs and union for
the pinned little-endian LP64 target. Built-in records and nested display lines
remain in the raw dump. C++ records, anonymous aggregates, flexible arrays,
packing extensions, other targets and other versions of the layout format are
outside this recipe's supported scope.

[Export.lean](Export.lean) elaborates three sample declarations and reads them
from Lean's environment. `lean.ndjson` is stdout from
`lean -DautoImplicit=false -DwarningAsError=true Export.lean`. The first line is
a version header. Subsequent lines carry declaration kind, name, pretty-printed
type and constants mentioned in its elaborated type. The definition row also
carries its pretty-printed value. The exporter selects the three named
declarations, with no theorem proof terms or inductive constructor bodies.

[schema-v1.json](schema-v1.json) defines a JSON Schema 2020-12 profile for the
AST root, converted layout, manifest and individual Lean lines. The AST profile
allows Clang's node-specific attributes. Run `check.py` to validate the schema
and output digests, regenerate the fixtures, compare native ASTs modulo pointer
IDs, and exercise rejection of incorrect layout text. With `--large` it also
generates the large AST twice and compares the stable output and generated C.

## Integration facts

- Native AST JSON Pointer `/inner/10/previousDecl` equals `/inner/9/id`.
  `/inner/10/inner/2/inner/3/kind` is `ReturnStmt`. The subscript at
  `/inner/10/inner/2/inner/2/inner/1/inner/0/inner/1/inner/0/inner/0/inner/1/value`
  is the JSON string `"0"`. [Clang AST](fixtures/clang-ast.json)
- `/provenance/target` is `x86_64-unknown-linux-gnu`. `/records/2` is
  `struct Packet`, with `sizeBytes=40` and `alignmentBytes=8`. Its direct field at
  `/records/2/fields/4` is `code`, at bit 70 with width 9, from raw dump line 38.
  Field 5 is the unnamed zero-width separator at bit 96.
  [Converted layout](fixtures/clang-layout.json) · [Raw dump](fixtures/clang-layout.txt)
- Lean line 3 is the definition `DaslProducer.packetMode` of type `Nat → Nat`
  and value `fun word => word % 8`. Line 4 is the theorem
  `DaslProducer.packetMode_example` of type `packetMode 13 = 5`, whose
  `/typeConstants/0` is `DaslProducer.packetMode`. [Lean NDJSON](fixtures/lean.ndjson)

## Lean acceptance

Build the core DASL JSON command and path elaborator with Lake, then run stock
Lean in two processes. The first compiles the four actual fixture inputs into
`AcceptanceData.olean` and its companion artifacts. The second imports that
module and checks the path proofs. Both processes use the checkout's
`lean-toolchain`. Run the following from the repository root.
[Core DASL JSON command](../../docs/projects/formats/dasl-json.md)

```sh
lake build --wfail +Silmaril.Formats.Dasl.Json.Elab +Silmaril.Formats.Dasl.Json.Certificate.Elab
lean_out=$(mktemp -d)
lake env lean --root=tools/dasl-producers -DautoImplicit=false -DwarningAsError=true \
  -o "$lean_out/AcceptanceData.olean" tools/dasl-producers/AcceptanceData.lean
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root=tools/dasl-producers -DautoImplicit=false -DwarningAsError=true \
    -o "$1/Acceptance.olean" tools/dasl-producers/Acceptance.lean
' sh "$lean_out"
```

Keep the generated companions beside the `.olean` files if moving the artifacts.
The input module reads the checked-in native AST, converted layout,
`schema-v1.json`, and Lean NDJSON directly. The consumer checks their source
certificates and byte counts, deep AST references and values, layout numbers,
matching schema identifiers, present nulls and missing paths, and declaration
rows. An edit to any input requires rebuilding the input module.
[Input module](AcceptanceData.lean) · [Consumer checks](Acceptance.lean)

These checks establish facts about the captured fixture bytes and their DASL
values. They cover the four small inputs. Compiler agreement, full JSON Schema
validation, and large-input performance are separate checks.

# SQLAR archives

`sqlar-lean` is a native Lean command with two argument grammars. The default
follows [standalone sqlar](https://sqlite.org/sqlar/info/4824e7389653a46fb628922182d732cf935a1c82).
The `ar` prefix follows the [SQLite shell](https://sqlite.org/cli.html#sqlite_archive_support).
Both use the same checked plan and the [SQLAR storage convention](https://sqlite.org/sqlar.html).

For read-only listing, [the opt-in native reader](sqlar-native.md) works without
Python or a SQLite connection and has a narrower admission profile.

## Build and try it

Use the repository's pinned Lean toolchain on Linux with procfs and trusted
Python 3.11+ on PATH. Python must include zlib and sqlite3 with serialization
support. The binary embeds the interpreter and can run outside the checkout.
The tests also need a C compiler and zlib development headers.

```sh
lake build --wfail sqlar-lean +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Cli.Spec.Sqlar.Thms
tool="$PWD/.lake/build/bin/sqlar-lean"
cd "$(mktemp -d)"
mkdir input output
printf 'sample\n' > input/item
"$tool" ar -cf example.db -C input item
"$tool" -lv example.db
"$tool" ar -xf example.db -C output
cmp input/item output/item
```

## Operation and option matrix

The [grammars](../../../Silmaril/Cli/Spec/Sqlar/Defs.lean) use
`Cli.Args`. Run `sqlar-lean --help` or `sqlar-lean ar --help` for long
spellings. Standalone takes the archive as its first positional operand.
In shell mode supply `-f FILE` and exactly one operation. There is no current
database. Both accept grouped flags, valued options, and `--` to end option
parsing. Shell mode also accepts bundles such as `ar cvfC FILE DIR item`.
Use `-- ar` to name a standalone archive literally called `ar`.

| Operation | Standalone | Shell | Operands and committed effect | Normal stdout |
|---|---|---|---|---|
| Create | — | `-c` | Zero or more source paths. Replace all archive members. | Silent |
| Insert | Default | `-i` | One or more source paths. Replace those names unconditionally. | Silent |
| Update | — | `-u` | One or more source paths. Skip equal name, mode and mtime. | Silent |
| List | `-l` | `-t` | Zero or more selectors. Read only. | One name per line |
| Extract | `-x` | `-x` | Zero or more selectors. Read archive, create fresh paths. | Silent |
| Remove | `-d` | `-r` | One or more selectors. Delete matching rows. | Standalone prints `DELETE ` and the listing. Shell is silent. |

Only the first three operations can initialize a missing archive or add
`sqlar` to an ordinary database. Update follows the actual
`arCreateOrUpdateCommand` SQL, which ignores size and contents. Recursive
source scans preserve operand order, sort children, and reject duplicate names.
Use `-C DIR` for an existing source or extraction root, defaulting to the
working directory. The archive path stays relative to the working directory.

- **Selection** defaults to all when there are no selectors. Standalone
  uses case-sensitive SQLite glob patterns and permits no matches. Shell
  strips trailing slashes and requires a direct match for every selector.
  It uses equality or `-g` glob matching and also matches descendants using
  the shell's `substr(name,1,strlen(pattern)+1)` rule. This byte count applied
  to text can miss descendants of multibyte prefixes. Glob supports `*`,
  `?`, bracket sets, ranges, and `^` negation. Wildcards can span slashes.
- **Verbose** `-v` lists size, stored length, octal permissions, UTC time and
  name in standalone mode. Shell lists symbolic mode, size, UTC time and
  name. Standalone counts characters for TEXT and bytes for BLOB. Verbose add
  reports names and standalone compression savings or link targets. Extract
  reports names. Shell removal stays silent. Archive reads use binary name
  order, including when the reference emits insertion or traversal order.
- **Standalone** `-n` disables compression when adding.
- **Shell** `-n` / `--dryrun` checks the proposed archive and selected links,
  prints `DELETE`, `PUT` and `EXTRACT` lines or the normal listing, and
  returns empty effects. It does not test destination freshness or simulate
  OS failures. SQLite itself prints SQL for several of these operations.
- **Process** behavior requires no stdin. Normal output follows successful
  interpretation and ends each line with LF. Success and help exit 0.
  Grammar errors, conflicting operations, missing operands and inapplicable
  options exit 2. Invalid archive, path, selection, codec and I/O errors
  exit 1. Errors go to stderr. A host failure after commit or during stdout
  can leave committed effects or partial output.

## Archive observation

The [model](../../../Silmaril/Formats/Sqlite/Sqlar/Defs.lean) observes the
five SQL values keyed by name and their decoded content. The schema is
`sqlar(name TEXT PRIMARY KEY, mode INT, mtime INT, sz INT, data BLOB)`.
SQLite affinity alone cannot enforce these storage classes.

| Entry | Mode type bits | sz | Data storage class and interpretation |
|---|---|---|---|
| Regular file | 0100000 | Decoded byte count | BLOB. Equal length means raw, including the empty BLOB. A shorter BLOB must decode as one complete zlib member of exactly the declared size. |
| Directory | 0040000 | 0 | NULL |
| Symbolic link | 0120000 | −1 | Nonempty UTF-8 TEXT target, at most 4095 bytes, without C0 or C1 controls or DEL. |

Mode retains the low 12 POSIX bits. Mtime is signed 64-bit integer Unix
seconds. No normalization, case folding or file-content text conversion
occurs. Names and selectors are relative UTF-8 paths of at most 4095 bytes
and 64 slash-separated components. Components have 1–255 bytes and exclude
dot, dot-dot, backslash, colon, controls, NUL and DEL. Missing directory
ancestors are permitted. Duplicate names and descendants of files or links
are rejected. Each input tree and the result have at most 1024 entries and
16 MiB total decoded file data.

All rows must pass admission even for list, selective removal and create.
The interpreter checks UTF-8, SQL storage classes, the reference DDL
(including the shell's comments), database integrity and bounded zlib
inflation. Lean checks the member relation and independently decodes
shorter BLOBs with the library's RFC 1950 decoder, including the trailer.
It compares the result with the supplied bytes. New compressed data is
chosen only when strictly smaller and checked by the same relation.

An edit removes the specified keys and replaces keys in the put list.
Every other five-column row retains its exact stored data and metadata.
The independent observation of unrelated ordinary tables includes their
schema, logical values, keys and rowids where applicable. The edit leaves
this observation unchanged. Archive rowids, page placement, free pages,
journal bytes, and whole-database byte equality are outside the contract.

## Interpreter preconditions and effects

The [Lean driver](../../../tools/sqlar-lean/SqlarLean.lean) and
[Python interpreter](../../../tools/sqlar-lean/adapter.py) communicate over
private pipes. The interpreter retains each snapshot by name. Lean returns
keys to erase, source keys with a packed/raw choice, and archive keys to
install. It never sends SQL assembled from names.

Use a quiescent, well-formed UTF-8 SQLite database and a trusted archive
directory. Existing archives must be unaliased regular files in rollback
mode without sidecars. Reads use a read-only transaction. Edits hold
`BEGIN IMMEDIATE` through planning and commit parameterized writes to
`main.sqlar`. Closing before commit rolls back. New files are assembled
in memory and published by an exclusive hard link from a temporary file.
Extra indexes or triggers on `sqlar`, alternative schema definitions and
foreign keys referencing `sqlar` on edit are refused. Foreign key actions
and trusted schema are disabled. These guards support the unrelated-table
contract under SQLite's normal transaction and integrity guarantees.

Use an exclusively controlled, case-sensitive Linux directory for extraction.
The root and its ancestors must be stable, with no concurrent renames,
mount changes, or hostile writers. Use a dedicated data directory for
untrusted archives. Source trees must also remain stable during the scan.

1. Lean checks the tree and requires each selected link target to be a safe
   relative path resolving directly to a **selected regular file** from the
   link's parent. External or dangling links may be archived and listed.
2. The interpreter opens root components and all parent directories by file
   descriptor with `O_DIRECTORY | O_NOFOLLOW`. Each selected top-level name
   must be absent, even if it would be an existing directory or dangling
   symlink. Archive sidecar names are reserved.
3. It creates private directories, then files with `O_EXCL | O_NOFOLLOW`,
   then symlinks. It sets file and explicit directory permissions to the low
   nine bits, restores mtimes without following links and finalizes directories
   in reverse name order so descendants precede their ancestors.
   Implicit directories have mode 0700. The destination root's
   own timestamps, access times, ownership, ACLs and special permission bits
   are outside the observation.

For an implicit directory, 0700 describes the low nine permission bits
(`(st_mode & 0o777) == 0o700`). On Linux the directory can also inherit
the setgid bit from its parent.

Archive validation and collision checks precede creation. Later failures
such as disk exhaustion or an unrepresentable mtime can leave newly created
paths. Extraction has no rollback or crash-durability guarantee.

## Evidence and boundaries

The [public theorems](../../../Silmaril/Formats/Sqlite/Sqlar/Thms.lean) cover
row admission and uniqueness, byte readback, source replay, create, update,
removal, untouched rows, list output and dry-run effects. `plan_iff`
characterizes acceptance of the [planner](../../../Silmaril/Formats/Sqlite/Sqlar/Plan.lean).
`execution` composes the abstract database and filesystem effects given
freshness. `plan_safe` and `installable_link` constrain the origin of writes
and their link targets. Both [CLI grammars](../../../Silmaril/Cli/Spec/Sqlar/Thms.lean)
are well formed.

The [CLI acceptance and replay contract](sqlar-cli.md) covers request
translation for both grammars, listing and transaction readback for
removal, insert, update and the logical edit in create. For
[selected regular files with single-component names](sqlar-cli.md#ordered-extraction-and-completion)
it relates ordered installation, partial failures and CLI completion
under explicit filesystem assumptions. A [one-directory profile](sqlar-cli.md#one-explicit-directory)
also covers creation, regular children and final directory metadata.
For [regular trees](sqlar-cli.md#implicit-parents-in-regular-trees),
the proof relates shared parents, preflight, ordered creation and
finalization to the functional footprint. It covers completed
installation and a first-file write failure. Interrupted finalization
of several explicit directories remains open.
Full interpreter refinement and glob
equivalence to SQLite remain open. Serialization, Python, SQLite, zlib
resource bounds, the compiler/runtime and OS calls remain trusted or
tested. The repository's general SQLite reader and restricted writer do
not currently supply this mixed-table transactional adapter. The existing
SQLite date renderer and Lean zlib decoder are reused directly.

From the repository root run

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [reference build](../../../tests/formats/sqlar/reference.sh) checks SHA-256
pins for [SQLite 3.54.1](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/shell.c)
and standalone sqlar. The default run uses checked-in sources. The second
command downloads the pinned standalone source or accepts `SQLAR_C` pointing
to a local copy. The [independent tests](../../../tests/formats/sqlar/check.py)
generate shell archives with and without extra tables, compare row projections
after edits, cross-extract, and test malformed rows, paths and process outcomes.

ZIP, append VFS, encryption prompts, the unsqlar executable alias, SQL/debug
traces and SQLite option abbreviations are unsupported. The
[native listing contract](sqlar-native.md#refinement-boundaries) describes
the remaining cursor and effect interpreter obligations.

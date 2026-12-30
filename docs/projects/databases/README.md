# Databases and analytics

[All projects](../README.md)

[Tables and columnar data](#tables-and-columnar-data) ·
[SQLite queries and execution](#sqlite-queries-and-execution) ·
[SQLite storage and file operations](#sqlite-storage-and-file-operations) ·
[Redis](#redis)

## Tables and columnar data

See also [typed CSV](typed-csv.md), [Hive partitions](hive-typed-partitions.md),
[Xarray](xarray.md) and [datetime interoperability](../numerics/README.md#dates-and-time).

- **[Relational foundations](relational.md)** — Typed tables and catalogs, aligned row/column
  round trips, materialized and finite stream query observations, and refinement with explicit
  or catastrophic undefined behaviour.
- **[Table and database query institutions](relational-query-institutions.md)** — Boolean
  row-existence queries, typed schema reindexing, table selection and singleton databases, and a
  bridge to checked SQLite point reads.
- **[Arrow and Parquet](arrow-parquet-coverage.md)** — Landed format profiles, proof and
  interoperability evidence, and pending connections.
- **[Time series](time-series.md)** — Typed relational observations, exact finite sampling
  and operations, additive noise, and error-budget candidates for continuous and smooth curves.

## SQLite queries and execution

Start with the [SQLite layer map](sqlite.md), then use the
[3.54.1 coverage inventory](sqlite-coverage-3-54-1.md) and the
[relational semantics guide](sqlite-track-d/README.md) to find the relevant contracts.

- **[SQLite query families](sqlite-query-families.md)** — Eight small workloads, a proof of
  bounded integer addition and comparisons with SQLite 3.54.1.
- **SQLite architecture** · [Architecture](sqlite-track-e/architecture.md) ·
  [Coverage](sqlite-track-e/coverage-v1.md) — Checked graph of the upstream figure and public
  contracts for the bounded compiler, VM, backend and accessories.
- **[SQLite Lemon parser](sqlite-lemon.md)** ·
  [Runtime and ELF contract](lemon-runtime.md) ·
  [Token source composition](lemon-token-source.md) — Typed grammar reader, logical and
  packed tables, fixed-depth runtime contracts and a bounded push checker with native SQLite
  differentials.
- **[SQLite virtual tables](sqlite-virtual-tables.md)** — Read-only planning, cursor
  lifecycle, checked omit and ordering claims, and a proved integer query with a pinned native
  comparison.
- **[Ordered SQLite result interchange](sqlite-ordered-result-interop.md)** — Checked
  INTEGER, BLOB and NULL conversion to mixed typed tables and Arrow events.
- **[SQLite connection security gates](sqlite-connection-security.md)** — Source-derived
  trusted-schema, DIRECTONLY/INNOCUOUS, virtual-table risk, extension-loading, ATTACH and
  query-only gates, with a disabled-profile exclusion over finite client sequences.
- **[SQLite state and operation sites](sqlite-state-operations.md)** — Checked shared-cache
  store and open indirect mutex-enter port, with a conditional execution interface.

## SQLite storage and file operations

- **[Value images and reads](../formats/value-images.md)** — Tagged SQL values, fixed storage
  kinds and NaN-free binary64 arithmetic.

Follow a read across layers with the [interaction map](track-a-reading-map.md) and the
[read bridge](sqlite-track-b/read-bridge.md).

- **[SQLAR archives](sqlar.md)** — Checked archive edits, a Linux extraction contract, and a
  native Lean command with standalone and SQLite shell argument grammars.
- **[SQLite tables over numbered pages](sqlite-page-database.md)** — Typed table and database
  representations over fixed-size page arrays, ordered replay and trace projection laws.
- **[Abstract SQLite VFS](sqlite-vfs.md)** — Dependent read-only and bounded read-write file
  contracts, with concrete byte backings and container machine traces.
- **[SQLite VFS-file read](sqlite-vfs-read.md)** — Typed `xRead` request and handler law;
  verified dispatch at one call site in the pinned x86-64 SQLite ELF.
- **[SQLite file control](sqlite-control.md)** — Source-derived Lean port of one locked VFS
  forwarding branch, with trace refinement and a pinned C probe.
- **[SQLite mutex boundary](sqlite-mutex.md)** — Typed release request and UB-aware wrapper
  contract, checked at the caller return or indirect handler entry of the pinned SQLite 3.54.1
  ELF.

See also [SQLite producer for the Lean HDD pilot](../hdd-sqlite.md).

## Redis

The [project overview](redis/README.md) links the roadmap and examples. The
[reference inventory](../redis-c1/README.md) records the upstream evidence.

- **[Redis](redis.md)** — A single-server command model with binary-safe strings and lists,
  atomic and concurrent outcomes, feature subsets and byte-KV correspondence, a checked argument
  grammar and a RESP request parser.

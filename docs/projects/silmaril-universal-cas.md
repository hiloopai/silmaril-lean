# Silmaril Projects on Universal CAS

A project snapshot commits to authored inputs, elaborated records, and evidence
with one immutable content identifier. Git supplies revision history and authored
inputs. A snapshot can link its predecessor and preserve Git provenance. A
SQLite projection supports Explorer queries and can be regenerated from the
checked project. Collection refs are the mutable names used to discover snapshots.

## Wire format

Structured blocks use canonical DRISL CBOR, decoded with the `Bdasl` profile of
`covalence-lib-dasl`. Record keys are text. Integers fit signed 64 bits, floats
are forbidden, and absent optional fields are omitted. Links use CBOR tag 42.
Project record CIDs use CIDv1 with DRISL and BLAKE3-256, the binary prefix
`01 71 1e 20` and lowercase base32 text starting `bafyr4i`. The byte
transport names the same digest with raw codec `55` and text starting
`bafkr4i`. Snapshot construction introduces no wall-clock timestamps.
See the [golden vectors](../schemas/silmaril-cas-golden-vectors.v1.json) and
the [pinned Covalence implementation](https://github.com/hiloopai/covalence/tree/050232b6f64c9e209cfa759955ecc5231692435e).

A `StorageRef` is one of the following maps. The default threshold is 8 MiB.
Forced Xorb uses the same representation as a blob above the threshold.

| Kind | Fields |
| --- | --- |
| `raw` | `kind`, `blob` (raw BLAKE3 link), `size`, `sha256` |
| `xorb` | `kind`, `manifest` (DRISL link), `raw_cid` (text), `size`, `sha256` |

Bytes at or below the threshold use raw storage. Larger blobs use the
Covalence FastCDC/Xorb format and keep the raw CID only as an identity, so the
closure contains the manifest and Xorb blocks without a second whole raw blob.
The logical bytes validate against length, SHA-256 and raw CID. Artifact
records also retain the Git blob SHA-1.

## Schemas

Every row below adds `$type = vc.cov.silmaril.project.<suffix>.v1`.
A question mark marks an optional field. CID text and native links are
distinct wire types.

| Suffix | Fields |
| --- | --- |
| `snapshot` | `schema_version` (1), `project_sid`, `name`, `version?`, `description?`, `parent?`, `git_commit?`, `git_repo?`, `source_tree`, `manifest_blob?`, `registry_blob?`, `dump?`, `lean_toolchain?`, `lean_export?`, `imports`, `indexes`, `object_index?`, `trust?`, `judgments`, `projection?`, `stats` |
| `artifact` | `raw_cid`, `artifact_sid`, `artifact_type`, `name?`, `package`, `paths`, `size`, `sha256`, `git_sha1`, `storage?`, `available?`, `doc?`, `derivation?`, `meta?` |
| `derivation` | `name`, `op`, `status`, `recipe?`, `toolchain`, `flags`, `environment?`, `receipt?`, `inputs`, `doc?`, `meta?` |
| `object` | `sid`, `kind`, `name`, `package?`, `module?`, `source_file?`, `location?`, `artifact_cid?`, `payload` |
| `problem` | `sid`, `name`, `node_kind`, `package?`, `module?`, `decl?`, `location?`, `args`, `inputs`, `instance_args`, `expectation?`, `direct_statuses`, `derived_statuses`, `verdict?`, `group_verdicts?`, `payload?` |
| `answer` | `decl`, `problem?`, `problem_sid?`, `module?`, `status`, `source_kind`, `tier?`, `axioms`, `location?`, `judgment?`, `payload?` |
| `edge` | `record_kind`, `record_name`, `pos`, `edge_kind`, `parent`, `parent_sid?`, `child`, `child_sid?`, `via?` |
| `marking` | `kind`, `key`, `target`, `class?`, `summary?`, `replacement?`, `payload` |
| `trust` | `schema` (`silmaril.trust-core.v1`), `toolchain?`, `producer`, `enforcement` (`report_only` or `strict`), `status` (`verified`, `violations`, or `incomplete`), `export_blob`, `exclusions_blob?`, `inputs`, `summary`, `violations_map?` |
| `projection` | `db_schema` (`silmaril.project-db.v0.1`), `projector_version`, `canonical_sql_sha256`, `canonical_sql?`, `sqlite?`, `sqlite_manifest?`, `sqlite_page_size?`, `httpvfs?`, `explorer_tree?` |

The project SID is 64 lowercase hex digits. `git_commit` is 40 lowercase
hex digits. The native links `parent`, `git_repo`, and `lean_export` point
to a snapshot, a `vc.cov.git.repo.v1` record, and a Lean export root,
respectively. The raw links `manifest_blob` and `registry_blob` name the
exact input bytes. The `source_tree` link names a `covalence-cas-fs`
directory with raw leaf mode (`LeafMode::Bytes` at the pin). It captures
the manifest, authored records, toolchain, and Lake configuration.
Project sources and docs may be included by a producer. Large artifacts
reach the closure through their storage refs.

The `dump` map holds `schema`, optional `toolchain`, and `storage`.
Each import holds `package` and optionally `project_sid`, `rev`, `url`
and native `snapshot`. Each judgment holds `kind`, optional `subject`
and native `cid`. Case-1 Erebor judgment and replay blocks, Work Kernel
conclusions and signed wiki-cas judgments retain their original schema
and CID. A judgment link requires its target and linked blocks in the
verified closure.

The `stats` map holds `artifact_count`, `derivation_count`,
`object_count`, `problem_count`, `answer_count`, `edge_count`,
`marking_count`, and a `root_verdicts` map from root name to verdict.

### Indexes and identity

The eight native links in `indexes` point to Covalence Prolly
`LexiconLayout` maps. Their nodes use `vc.cov.prolly.leaf` and
`vc.cov.prolly.branch`. Lexicon keys are CBOR byte strings containing
printable UTF-8 without control characters so Galadriel can show them as text.

| Index | Key | Value |
| --- | --- | --- |
| `artifacts` | `<raw_cid>` | artifact |
| `artifact_paths` | `<package>/<path>` | `artifact_cid`, `artifact_sid`, `package`, `path` |
| `derivations` | `<name>` | derivation |
| `objects` | `<kind>/<name>` | object |
| `problems` | `<name>` | problem |
| `answers` | `<decl>` | answer |
| `edges` | `<record_kind>/<record_name>/<pos:08>` | edge |
| `markings` | `<kind>/<key>` | marking |

Use `ScopeId` for storage retention, `DomainId` for persistent numbering,
and `Arena` for a process-local handle table. An ObjectIndex uses the
32-byte project SID as its DomainId and the decoded 32-byte object,
problem or artifact SID as its ObjectId. Bindings link the object IDs to
typed record CIDs. Relations connect DAG endpoints by ObjectId. The
pinned ObjectIndex emits `vc.cov.object-index.v2` for a nonempty
relation map and v1 otherwise. The snapshot field is optional and the
current packer emits it when a v2 descriptor exists. Initial assignments
use sorted index and record keys. Child packs reuse existing domain
numbers by opening the parent index.

### Trust and projection

The trust record wraps the frozen JSON export from
[Silmaril PR #124](https://github.com/hiloopai/silmaril-lean/pull/124).
The export and optional exclusions sidecar keep their exact bytes. The
sidecar's `export_sha256` binds its exclusions to the export bytes.

| Trust field | Keys |
| --- | --- |
| `producer` | `tool`, `profile`, `ceiling`, `main_module`, all required strings |
| `inputs` | Optional SHA-256 strings `policy_toml_sha256`, `regions_toml_sha256`, `lean_toolchain_sha256`, `exclusions_sha256`, and optional short string `policy_pin` (for example `0294950de3d882b2`). Absent or null export values are omitted. |
| `summary` | Exactly nine integers, `procedure_count`, `set_count`, `policy_count`, `module_count`, `use_count`, `decl_count`, `violation_count`, `unresolved_count`, `excluded_count`. |

`exclusions_sha256` binds the export's `scripts/trust-profile-exclude.txt`
input. Summary counts describe the frozen export. `violation_count` counts
every violation entry across all declarations, including declarations
covered by a sidecar. `excluded_count` counts entries in the export's
`excluded` array. A violations map,
when present, uses declaration names as printable Lexicon keys.
Report-only mode records the export's findings. Strict mode requires
matching inputs and complete evidence without remaining violations. The
trust record describes the supplied export and its local input checks.
It is not a signature or independent kernel replay.

The projection hashes the canonical SQL, optionally stores the SQL and
SQLite as `StorageRef` values, and links the BLAKE3 page-verification
manifest from `covalence-sqlite-cas`. Use download verification to hash
the entire database before opening it. Use manifest verification to
check HTTP range responses before SQLite sees those bytes. The trusted
input for this mode is the snapshot CID and its linked manifest.
`sqlite_page_size` and `httpvfs` describe the SQLite projection.

### Explorer website

Use `cas pack --dump <dump> --explorer-dir _site --store dir:blocks` to
include a completed static bundle. Paths are relative to the project
directory, and absolute paths are accepted. The default SQLite projection
is generated from the checked dump. Supply `--sqlite <path>` with
`--dump` to store the exact bytes of an existing standalone SQLite
database in rollback journal mode. The packer checks the canonical project
rows against the dump and allows additional tables, such as the corpus
tables added by `make pages`. The page size and range manifest describe
the stored bytes. This command packs the output of `make pages`.

```sh
sil project cas pack --dump .lake/silmaril/dump.json \
  --sqlite _site/project.sqlite --explorer-dir _site --store dir:blocks
```

The root path `project.sqlite` is reserved, including ASCII case variants.
When the input bundle contains that file, its bytes must match
`projection.sqlite` exactly and the packer omits the file from the tree.
The database lives in its existing `StorageRef`, with Xorb above the
default 8 MiB threshold. When packing with `--explorer-dir` or
`--sqlite`, SQLite raw storage is capped at 32 MiB even if
`--xorb-threshold` is higher. Larger databases stream through FastCDC
to Xorb v1 packs with a 31 MiB input budget per pack and a 32 MiB
physical block limit. The Xorb manifest keeps the whole-file raw CID
as an identity. Verification streams reconstructed bytes through the
SQLite page and whole-file digest checks. A bundle may omit the file because materialization
always restores it from the projection. Materialization restores static
files and empty directories under `_site/` and copies the database there
from `.lake/silmaril/project.sqlite`.

`projection.explorer_tree` is a native link to a
[`covalence-cas-fs` directory](https://github.com/hiloopai/covalence/blob/050232b6f64c9e209cfa759955ecc5231692435e/crates/cas/fs/README.md#directory-format-v1)
encoded as the following DRISL tuple.

```text
["covalence.fs.dir.v1", 0, [[name_bytes, kind, link], ...]]
```

- Mode `0` means `LeafMode::Bytes` at every directory. Each directory
  occupies one block, including an empty directory with children `[]`.
- Each name is a CBOR byte string containing one UTF-8 path component.
  Children have unique names sorted lexicographically by unsigned bytes.
  Names preserve case and Unicode bytes. Empty names, `.`, `..`, slashes,
  backslashes, colons and NUL are rejected. The packer rejects symlinks and
  other filesystem entries besides regular files and directories. The
  maximum directory depth is 128 below the root.
- Kind `0` points to exact file bytes with a raw BLAKE3 CID
  (`01 55 1e 20` plus the digest). Each static asset fits in one block
  of at most 32 MiB. Kind `1` points to another directory with a
  DRISL BLAKE3 CID (`01 71 1e 20` plus the digest).
- Links are CBOR tag 42 over a byte string containing a leading `00`
  followed by the binary CIDv1. Verification checks directory structure
  and the content hash of every linked block. Both block transport
  and CARv2 include all these links in the snapshot closure.

A gateway can resolve the snapshot's projection and look up each
URL-decoded path component by exact UTF-8 bytes in the tree. Route
directory requests to the directory's `index.html` when present and
serve raw leaves with the appropriate media type. Resolve the root
`/project.sqlite` from `projection.sqlite`. For raw storage, serve
identity-encoded byte ranges from the raw block. For Xorb storage,
reconstruct the requested range from the portable Xorb blocks, or
use `/xorb/blobs/<manifest_cid>` where the Hosted CAS endpoint supports
the blob's size and has the exact manifest. The Xorb `raw_cid` identifies the whole SQLite file.
Return HTTP `206` with `Content-Range` for valid range requests.
Clients can use `projection.sqlite_manifest` to verify range bytes.

## Transport and migration

A `dir:` store uses `blake3/<52-character lowercase base32 digest>/bytes`.
It can be served by a read-only HTTP origin or public R2 edge supporting
HEAD, GET and single byte ranges with 206 and Content-Range.
`redb:` stores local blocks transactionally. `car:` reads and writes
CARv2 closures with typed root CIDs. The `public:` adapter uses the R2
digest path. It sends no authorization header.

Hosted CAS moves raw BLAKE3 blocks via GET, HEAD and PUT, either at
`<endpoint>/<raw_cid>` or under `<endpoint>/namespaces/<collection>/`.
The CAR data-plane routes are POST `/car` and GET `/car/<drisl_cid>`.
The logical Xorb blob routes are POST `/xorb/blobs` and GET/HEAD
`/xorb/blobs/<manifest_cid>`. A bearer is supplied only to configured
Hosted CAS endpoints. Keep protected blocks and credentials out of
public edge deployments.

The control plane exposes GET/PUT `<control>/<collection>/refs/<ref>`
and GET/HEAD `<control>/<collection>/blocks/<raw_cid>`. A ref update
uses a JSON raw CID with `If-None-Match: *` for create or a quoted
`If-Match` revision for compare-and-swap. Upload and verify the closure
before changing the ref. A stale revision or missing target leaves the
ref untouched.

1. Keep `silmaril.toml`, authored records and the locked artifact registry
   in Git. Run `sil project lock` and `sil project lint`.
2. Run `sil project cas pack --store dir:blocks`. Add `--dump dump.json`
   for a checked projection and `--parent <cid>` when the store contains
   the previous closure.
3. Run `sil project cas verify <cid> --store dir:blocks`.
   Copy a closure with `cas fetch <cid> --store dir:blocks --to car:project.car`.
4. Publish blocks with `cas publish <cid> --store car:project.car
   --endpoint <namespace-url>`. To move a collection ref in the same
   command, supply its URL with `--ref-url` and optionally
   `--revision`. Hosted credentials come from `SIL_CAS_TOKEN`.
5. Consumers pin the snapshot CID, compare Prolly roots with `cas diff`,
   inspect links with `cas inspect`, or query `cas sqlite-query` with
   `--verified-ranges` for a trusted page manifest. Use
   `cas materialize --out <fresh-directory>` to restore captured inputs.

The CLI transports Hosted CAS closures as individual block requests or as
CARv2 with `--car-transport`. Consumers can resolve a Hosted ref with
`cas fetch --ref-url`. Xorb blobs can be reconstructed from their
portable closure blocks. For large Explorer databases, pack and publish
from a `dir:` store with the default per-block transport. It avoids
buffering a CAR in memory and works when the archive exceeds the
server's aggregate request limit. CAR upload spools to a temporary
file. Opening a `car:` store loads the archive's blocks into memory.

For large databases, serve ranges from the portable Xorb closure.
The current Hosted logical Xorb endpoint limits the entire blob to
256 MiB. For supported blobs with Hosted-compatible packing, use
`--xorb-endpoint` for logical Hosted upload and SQLite reads.

The source-only packer includes local registry artifacts and links
in-tree Lake path imports. Dump-backed packing also checks the existing
Lake inputs and derives the SQL projection from the existing checker. Git repo and Lean export links are reserved by the schema for
producers that supply those blocks.

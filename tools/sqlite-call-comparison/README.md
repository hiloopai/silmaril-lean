# SQLite source and ELF call comparison

The replay pairs one SQLite library amalgamation with four x86-64 Linux shared
objects. It reproduces three pinned GCC corpus ELFs byte-for-byte and builds a
controlled Clang ELF. The atlas adapter supplies physical AST locations. The
modular C adapter consumes the controlled Clang capture by its DASL node and
site keys, with the capture receipt and logical source lines. The measurements
describe static observations and candidates for review. [Results](RESULTS.md)

## Replay

Use x86-64 Linux with Docker BuildKit, Git, Rustup and a C linker, Python 3.11+
with pyelftools 0.32, Clang 19 development libraries, GNU binutils,
`llvm-objdump-19`, curl, unzip and gzip. On Debian 13 the compiler, analysis and
decoder packages are `build-essential clang-19 libclang-19-dev python3-pyelftools
binutils llvm-19`. The replay uses host networking for Docker and the Debian
snapshot and package pins in [Dockerfile](Dockerfile). Set
`SQLITE_COMPARISON_CA` to the CA bundle for the Docker build if it differs from
the Debian path. Rust dependencies come from the exporters' lockfiles.

```sh
out=$(mktemp -d)/sqlite-call-comparison
tools/sqlite-call-comparison/replay.sh "$out"
(cd "$out" && sha256sum -c SHA256SUMS)
jq '.source, .binary, .components.btree' "$out/3.54.1/gcc-o2/summary.json"
gzip -dc "$out/3.54.1/gcc-o2/comparison.json.gz" |
  jq '.binary_sites[] | select(.site == "00000000000117ba")'
```

The script reads the exact producer revisions listed below and stages their
files in temporary directories. Their merge status has no bearing on the
replay. The primary ELF uses the pinned exporter's CLI. The additional ELF
driver compiles the same ELF, decoder and graph inventory modules unchanged,
with an artifact-specific digest and scope. The component labels use the
existing ownership rules.

| Producer or contract | Revision |
| --- | --- |
| [Source atlas #5404](https://github.com/hiloopai/silmaril-lean/pull/5404) | `469b0ef47fab1da1f0aedfa3659609aaac90bd82` |
| [ELF inventory #5497](https://github.com/hiloopai/silmaril-lean/pull/5497) | `1e329d84910e3792fea6ecee31d99d7bc68320d7` |
| [Component presets #5498](https://github.com/hiloopai/silmaril-lean/pull/5498) | `0bd8f62ac2fd1157f144af5cf0f80082e9009868` |
| [DASL value contract #5499](https://github.com/hiloopai/silmaril-lean/pull/5499) | `cc41fe06e8ca844b409a3d1412dd66b65adedb14` |
| [Modular C exporter #5509](https://github.com/hiloopai/silmaril-lean/pull/5509) | `30932cabb6cf16fca40e010039c1c61a1a2fe838` |

The GCC/Clang matrix uses extra SQLite defines and `-fno-builtin`. Its ELF
analyzer is the upstream basis for the pinned ELF exporter. This replay
uses the corpus settings from the build receipts. [Matrix #5406](https://github.com/hiloopai/silmaril-lean/pull/5406)

## Output

| File | Contents |
| --- | --- |
| `<release>/frontend/*` | Source and header digests, compiler flags and packages, and the exact-GCC-input libclang probe for 3.54.1 |
| `<release>/<profile>/summary.json` | Provenance, counts, component denominators and cross-component observations |
| `<release>/<profile>/comparison.json.gz` | Function identities, source call sites, ELF node and site outcomes, DWARF ranges and coverage gaps |
| `<release>/<profile>/graph.value.json.gz` and `inventory-evidence.json.gz` | Input ELF graph and exporter evidence for each distinct ELF |
| `3.54.1/clang-o2/libsqlite3.so.gz` | Controlled ELF used by both Clang comparisons |
| `3.54.1/clang-o2-modular/capture.json` and compressed capture and source graph files | Producer receipt, exact preprocessed C and macro files, source graph and sidecar |
| `<release>/<profile>/sample-checks.json` | Selected disassembly, source references and independent debug lookups |
| `input-revisions.json` and `SHA256SUMS` | Producer pins and output digests |

The JSON schemas are identified by `silmaril/sqlite-call-comparison/v1` and
`silmaril/sqlite-call-comparison-summary/v1`. In the comparison, a source call
key is `[caller function ID, site ID]` scoped to its translation unit. Atlas
IDs use the function definition's physical position and name. Modular IDs
retain the producer's `fn:` and `call:` keys under the capture ID. The source
graph and evidence are bound to the hash of the exact preprocessed bytes.
Expanded offsets and their ordinals are local to that capture.

In both adapters, the ELF key is `[caller, site]` from DASL v1 with link-time
addresses. The join retains both graphs' coordinate systems. The ELF graph and
sidecar must agree on artifact, model, scope and site keys. The modular graph
and sidecar must agree on their graph/capture identities and every listed
site's target and policy. Source-syntax `finite` rows and machine `open` rows
keep their producer policies. See the [DASL value contract](https://github.com/hiloopai/silmaril-lean/pull/5499).

## Join and scope

- For GCC, an independent `-g` rebuild supplies debug metadata after equality
  checks on allocated section contents and virtual addresses, except for the
  build ID, and on the complete defined function symbol table. The pinned
  `-g0` ELF supplies the instruction inventory. For Clang the inventoried
  binary carries its own debug data and a source line-table checksum.
- For an out-of-line identity, DWARF connects a concrete subprogram range
  start to a function span. The declaration's main file, name and line must
  resolve to a source definition, using its column when it disambiguates the
  definition. At an instruction inside an inline range the deepest matching
  instance supplies the source caller. Competing identities and unattributed
  inline frames retain their own outcomes. ELF symbol names identify the
  names at an address. Connecting those names or recognized clone suffixes
  to C without debug coordinates remains a heuristic.
- A direct function-entry candidate is a decoded direct CALL or across-span
  unconditional JMP from a function span to a function entry. A jump between
  ranges of the same concrete DWARF subprogram is recorded as a partition
  transfer and excluded from this candidate denominator. Other JMPs are tail
  candidates. The interior, PLT and relocation rows retain their own
  dispositions. A call into a PLT thunk and a loader symbol hint stay visible
  at their original graph keys.
- Pair counts de-duplicate by attributed source caller and target. The
  location join lists all matching call candidates on the same line or at the
  same physical expansion point for each eligible machine site or DWARF
  inlining instance. Only unique point candidates contribute to the
  corresponding point count. A source site can account for several machine
  sites or inline instances. Separate per-direction counts preserve that
  distinction.
- In the modular adapter, a hashed main input permits a logical file/line
  comparison. The original .i locations remain available. A line marker can
  redirect attribution, and its column belongs to expanded text. The
  physical expansion and spelling fields stay null. The macro environment
  and directive history supply build evidence. Logical line candidates have
  separate unique and ambiguous counts.
- Component ownership follows the #5498 label rules. Distinct source-pair
  rows group by logical source caller. Binary site rows group by physical ELF
  caller span. Inline caller attribution, name changes and component
  boundaries can make these populations differ. The summary reports source
  pair crossings and binary site crossings independently.
- Source scope is the selected SQLite amalgamation. Shell, separately
  compiled extensions and implementation bodies in system headers are
  outside it. Binary scope is the exporter's decoded symbol and linker spans.
  Uncovered executable bytes, skipped symbols, conditional exits, computed
  jumps, unresolved indirect calls and empty hint lists remain visible.
  Runtime loader resolution, executions and call-target containment are
  outside the measured scope. Syntactic sites can be dead, folded, inlined,
  duplicated or lowered without a CALL instruction.

The modular C adapter uses the released capture and sidecar schema through
stable graph keys within a capture. A source capture for the exact pinned GCC
frontend remains outstanding. The current capture CLI uses Clang driver
switches, and its libclang parser rejects the unmodified GCC preprocessed
input. The replay saves the parser result against that exact input digest.

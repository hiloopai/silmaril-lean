# Design

Silmaril is a reusable Lean library, organized around independently reviewable
formalization topics. Every released topic should include its definitions,
theorems, dependencies, scholarly sources and instructions for checking it.
Exploratory notes, paper assets and agent traces are outside the library.

One root Lake project builds the shared library and its executables. The
[Wasm toolkit](projects/wasm/wasm.md) is the first tool family. The
[project index](projects/README.md) groups the guides to shipped code and planned work by topic.
Policies below describe the intended library shape, not evidence that every
proposed API or automated check has shipped.

## Library and tools

- `Silmaril/`: language models, shared compiler machinery, codecs and proofs.
- `tools/`: thin executable drivers and native integration checks.
- `scripts/sil`: the tool-family dispatcher, staged as `build/bin/sil`.
- `docs/projects/`: a guide to each major development and its contracts.
- `build/bin/`: generated standalone commands and the dispatcher.

The included Wasm and logic developments retain their implementation namespaces as a
reviewed exception to the header and region layout below. Lambda calculi live in
`Calculi`, with longer STLC and parametricity proofs extracted into `Proofs`. Reusable APIs are
factored into definitions, theorem statements and proof modules incrementally.
This preserves executable behavior and theorem assumptions while reducing what
an API reader must review. The root build checks every included library module.

Lake owns the Lean dependency graph and native compilation. A thin Makefile
stages binaries and invokes release checks. Another build system can orchestrate
Lake later if non-Lean components justify it; the first release has one build
graph and one dependency lockfile.

## Concrete bytes

Use `UInt8` for concrete byte values. When the name `Byte` helps, import
[`Silmaril.Prelude.Byte.Defs`](../Silmaril/Prelude/Byte/Defs.lean) and use
`Silmaril.Prelude.Byte`. This abbreviation shares all of `UInt8`'s operations
and instances. Qualify the name around other scoped byte types.

Write `(0xff : UInt8)` for a byte and `0xff#8` for a `BitVec 8`. Numerals and
`UInt8.ofNat` reduce modulo 256. Check `n < 256` before converting a natural
number if overflow must be rejected. Keep width-indexed bitvectors, symbolic
values and wider integers in their original domains. At an eight-bit boundary
use `UInt8.ofBitVec` and `UInt8.toBitVec`, or `UInt8.ofFin` and `UInt8.toFin`
for `Fin 256`. See the [round-trip checks](../Silmaril/Prelude/Byte/Tests.lean).

## The square

Each repository has the same three layers. Imports run upward:

```
headers (Defs, Thms)  ←  Proofs  ←  Raw
```

- **Headers** are what a person audits: definitions, and the statements of the
  theorems we claim. They live at `Silmaril/<Region>/<Topic>/Defs.lean` and
  `Thms.lean`.
  - Splitting definitions from statements is forced by the import direction:
    proofs need the definitions, and the theorem headers need the proofs.
  - A `Thms` header restates each theorem and points at its proof, which it
    imports with a plain (non-`public`) import. In the module system, theorem
    bodies and non-public imports are not part of a module's interface, so
    downstream modules see only the statements.
  - A statement that is only definitionally equal to the proof's type is fine:
    the header's declared type is what the kernel checks.
  - Put specialized theorems in an opt-in `<Topic>/<Feature>/Thms.lean`
    header. Import proofs privately and the header only where needed.
    Re-export it from a stable header only if it belongs to the common API.
    Adding a theorem there can make Lake rebuild transitive importers even
    when intermediate `.olean` files are unchanged.
- **Proofs** are good, non-trivial proofs. They are semi-stable, and only reached
  through the headers.
- **Raw** is agent output: valid but unrefined, and never an API. Refining moves a
  proof down to `Proofs`; the raw version is deleted or kept as a reference.
- Proofs of about three lines or fewer stay inline in headers. A separate
  `Proofs` declaration is for real work.

**Rules.** No module imports another topic's `Proofs` or `Raw`. A region imports
only the regions in its `deps` ([`regions.toml`](../regions.toml)). Views are
leaves. CI builds with warnings as errors and runs `scripts/check-layout.sh`, which
checks some textual layout restrictions. It does not yet enforce the full region
DAG, every same-topic restriction, or transitive axiom policy. Review those
properties explicitly until their checks are implemented.

## Regions

Regions are the core subprojects, small enough that an agent working on one
needs only that region's files plus the headers of the regions it depends on.
The intended region map and dependencies are recorded in `regions.toml`:

```
Prelude
└ Semantics
  ├ Logic ─ Computability
  │ └ ProofFormats (+ Formats)
  ├ Numeric ─ Science
  │ └ Crypto ─ Formats
  └ SSA (Semantics, Logic)
    ├ Calculi (+ Formats)
    ├ GPU (+ Numeric) ─ Languages (+ Formats)
    └ Machine (+ Numeric, Crypto, Formats)
      └ Wasm (+ Logic)
```

**Initial implementation order:**
1. A small shared transformation-contract API with a worked client. Keep total,
   invariant-preserving optimizations distinct from partial heterogeneous compiler
   passes, and prove adapters where their semantic obligations agree.
2. Refine the Wasm toolkit's shared interfaces: reproducible fixtures, exact
   theorem assumptions, and separate executable and proof-root build instructions
   accompany its current package. Broader input and optimization coverage remain
   explicit development targets.
3. Expand the semantic and compiler interfaces, SSA and Elgot developments, logics,
   instruction sets and other topics through small reviewed additions.

Each topic is cleaned, cited and deduplicated while it is added. Research and
library development may proceed in parallel; a broad source freeze is not needed.
Compatibility scaffolding and migration records are not part of the library.

## Views

Views are leaves: library regions do not import them. `Papers`, `Standards`
and `Thesis` re-export and restate without non-trivial proofs. `Courses` may
keep proofs inline so a reader can follow a self-contained development.

- **`Courses/<University>/<Course>/`** follows a course and its exercises, with
  numbered references, explicit coverage and checking instructions. Shared
  foundations live in library regions beneath the course view.
- **`Papers/<Key>/`**:
  - `Defs.lean`: the paper's definitions, re-exported, or stated in the paper's
    own form when they originate there;
  - `Relations.lean`: how those definitions relate to the general library
    versions;
  - `Thms.lean`: the paper's results under its numbering, each restated and
    pointing at the library proof.
- **`Standards/<Key>/`**: the same, for RFCs, ISA manuals and the Wasm
  specification.
- **`Thesis/<Chapter>/`**: imbrem/thesis, following the text as it is written. The
  thesis repository will eventually depend on this one.

The same theorem may be re-exported from several views; that is the point.

## Proof obligations and policy (stage 0)

Everything here is a convention, with no new Lean metaprogramming. Each later
stage only automates what the previous one does by hand.

- **Main is strict:**
  - no `sorry`, no new `axiom`, and no warnings;
  - axioms limited to the standard three, plus the exceptions in
    [`policy.toml`](../policy.toml).
- **Open goals on branches** are `sorry`'d theorems in a `Task` namespace. The
  *proof front* of a theorem is the set of `Task.*` declarations it depends on.
- **Before merging,** each `Task.x` is either proved, or *frozen*: it becomes
  `def Task.x : Prop := …`, and every theorem that used it is restated as
  `theorem foo_of (h : Task.x) : …`. Freezing is the deduction theorem: a proof
  that assumed `Task.x` becomes a theorem with `Task.x` as a hypothesis.

**Later stages:**
1. Script freeze and unfreeze.
2. A `task` tactic that turns the current goal into a standalone `Task`
   statement.
3. `@[proves X]` lookup, so headers find their proofs, and policy attributes in
   the source.

## Data

[`data/`](../data/README.md): JSON and CSV dumps with source manifests. These
are processed in Rust on covalence; SQLite is a build output.

## Citations and claims

Cite public scholarly sources using author, title, version, stable URL or DOI,
exact artifact SHA-256, and relevant section/theorem/page locators. The hash
identifies the artifact variant; a converted PDF and its original PostScript
must not be presented as the same bytes. Do not distribute papers or include
private acquisition paths, catalogues or provenance records.

State what the theorem establishes, including invariants, host/profile policies,
resource assumptions and supported observations. Mark planned results as plans.
A tested fixture is not a general correctness theorem, and building an executable
does not check a separately imported proof root.

## Tooling and release gates

The implemented checks are the Lake build and the textual layout script. Full
region-dependency enforcement, transitive axiom auditing and independent checker
exports remain planned tooling. Do not describe those policies as already
automatically enforced.

Each substantial example needs a reproducible clone/build recipe, a guide to its
main definitions and theorems, and accurately reported checks. Publish draft PRs
early; make them ready for CI once their scope is reviewable. Release only after
the required checks pass. Code and documentation must be understandable and
verifiable using this repository and its public dependencies.

## Process memory adapter

[`Process.Memory.Canonical`](../Silmaril/Process/Memory/Canonical.lean) exposes
the finite process byte map as a deterministic `Machine.Memory`. Its `backing`
uses `Memory.ofReader` to convert each stored `BitVec 8` to a `UInt8`.
Both byte conversions round-trip. A stored zero gives `some 0` and a singleton
point. A missing byte gives `none` and an empty point, even in a readable region.

`project` pairs this backing with the original ordered list of regions.
`recomposeBacking` keeps that list and uses the caller's finite `ByteMemory`.
Supplying the original map recovers the process memory. To recover a given
projection, `project_recomposeBacking` requires the supplied map's converted
lookup to equal the projection's reader at **every** address, including holes.
An arbitrary canonical reader need not have a finite map.

Backing lookup does no permission or routing checks. A stored byte can be
executable and unreadable as data. The [process API](../Silmaril/Process/Memory.lean)
still checks permissions across the whole span, including the address bound
for an empty access. `readWith_backing_get` projects a successful read.
`readWith_eq` gives the converse when the span is permitted and all requested
bytes are present. A successful `writeBytes` preserves the full region list,
projects the bytes written and leaves every other lookup unchanged. Region
overlap, loading and image access routes retain their existing behavior.

Run the adapter examples and the existing image access checks with the pinned
toolchain.

```sh
lake build --wfail Silmaril.Process.Memory.Canonical \
  Silmaril.Process.Memory.Canonical.Checks \
  Silmaril.Process.ImageAccess.X86.Checks \
  Silmaril.Process.ImageAccess.X86.FragmentChecks
```

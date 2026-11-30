# WebAssembly (Wasm) toolkit

Seven tools written in Lean 4, a proof assistant, follow Binaryen version_133
command conventions. Each ships with executable code, formal contracts and
correctness theorems for supported operations.

## Build and check

Requirements:

- [elan](https://github.com/leanprover/elan), which installs the pinned Lean version;
- Git, GNU Make and a native C toolchain;
- Python 3.11+ and Node.js 24+.

From the repository root:

```sh
make cache
make check
```

This compiles the complete included library, tools and theorem modules, then
runs native checks, including independent execution in Node. It also builds
`wasm-shell-lean`, a positional test helper. Public dependencies are pinned;
no vendored source or paper downloads are needed.

`make tools` builds and stages the seven commands and the `sil` dispatcher under
`build/bin/`. Add that directory to `PATH`, or use `build/bin/sil wasm opt --help`.

## Try the example

```sh
python3 tools/binaryen-lean/test-release-demo.py
```

The test checks this pipeline and a second example that serializes a constructor's
global assignment and returns `9`:

```mermaid
flowchart TD
  A["Assemble provider and consumer<br/>wasm-as"] --> B["Remove dead code from provider<br/>wasm-opt"]
  B --> C["Link the modules<br/>wasm-merge"]
  C --> D["Keep selected exports and reachable functions<br/>wasm-metadce"]
  D --> E["Convert to text and back<br/>wasm-dis → wasm-as"]
  E --> F["Invoke run and obtain 42<br/>wasm-shell"]
```

<details>
<summary>Run each step and inspect the files</summary>

```sh
wasm_bin=build/bin
wasm_examples=tools/binaryen-lean/examples/release
wasm_demo=/tmp/wasm-demo
mkdir -p "$wasm_demo"

"$wasm_bin/wasm-as" "$wasm_examples/provider.wat" -o "$wasm_demo/provider.wasm"
"$wasm_bin/wasm-as" "$wasm_examples/consumer.wat" -o "$wasm_demo/consumer.wasm"
"$wasm_bin/wasm-opt" "$wasm_demo/provider.wasm" --dce -o "$wasm_demo/optimized.wasm"
"$wasm_bin/wasm-merge" "$wasm_demo/optimized.wasm" Provider "$wasm_demo/consumer.wasm" Consumer -o "$wasm_demo/linked.wasm"
"$wasm_bin/wasm-metadce" "$wasm_demo/linked.wasm" --graph-file "$wasm_examples/roots.json" -o "$wasm_demo/public.wasm"
"$wasm_bin/wasm-dis" "$wasm_demo/public.wasm" -o "$wasm_demo/public.wat"
"$wasm_bin/wasm-as" "$wasm_demo/public.wat" -o "$wasm_demo/rebuilt.wasm"
"$wasm_bin/wasm-shell" "$wasm_demo/rebuilt.wasm" --fuel 100 --invoke run
cat "$wasm_demo/public.wat"
```

The invocation prints `return [i32:42]`. The final module exports only `run`.
Merge arguments use Binaryen's `FILE NAME` order. The [graph file](../../tools/binaryen-lean/examples/release/roots.json)
marks `run` as an entry point, retaining it and the functions it needs.

</details>

To explore optimizer options:

```sh
build/bin/wasm-opt --print-passes
build/bin/wasm-opt --print-presets
build/bin/wasm-opt -O2 --print-pipeline
```

A **preset**, such as `-O2`, selects a list of passes (program transformations).
These commands list implemented transformations and missing upstream schedule entries.
Unsupported inputs and options produce errors.

## Tools and current scope

Each tool links to its main theorem module. The
[contract inventory](../../tools/binaryen-lean/release-manifest.json) lists the exact
functions, theorems, assumptions and restrictions.

| Tool | Supported operation | Main boundary |
| --- | --- | --- |
| [wasm-as](../../Silmaril/Wasm/Binaryen/Toolkit/AsBinaryenSound.lean) | Convert supported original WAT and documented Binaryen macros into a valid module with the same meaning. | Source and proposal coverage is incomplete. |
| [wasm-dis](../../Silmaril/Wasm/Binaryen/Toolkit/DisassembleLegacySound.lean) | Convert supported binaries into text denoting the same decoded module. | Does not validate input. Extension syntax proofs do not prove extension execution. Complete disassemble–assemble acceptance is unfinished. |
| [wasm-opt](../../Silmaril/Wasm/Binaryen/Exe/SelectedCleanupSound.lean) | Select and compose proven transformations, including restricted inlining and dead-code elimination. | Full upstream algorithms, presets and input coverage remain incomplete. |
| [wasm-merge](../../Silmaril/Wasm/Binaryen/Toolkit/PolicyMergeSound.lean) | Checked in-order function linking, export-name policies and supported silent starts; output behavior is included in source behavior. | General linking of stateful modules, cycles and metadata flags remains incomplete. |
| [wasm-shell](../../Silmaril/Wasm/Binaryen/Toolkit/ShellSpecSound.lean) | Initialize a binary module and invoke an export with a step budget. Successful results correspond to Core execution. | No imported hosts or upstream text test-script interface. Exhausting the budget is inconclusive. |
| [wasm-ctor-eval](../../Silmaril/Wasm/Binaryen/Toolkit/CtorEvalFallbackSound.lean) | Serialize one i32/i64 constant assignment in the recognized module shape. | Other decoded valid shapes retain the original bytes. |
| [wasm-metadce](../../Silmaril/Wasm/Binaryen/Toolkit/MetaDCEFallbackSound.lean) | Keep graph-selected exports and remove unreachable functions. | Closed numeric function-only optimization fragment; other decoded valid shapes retain the original bytes. |

### Relational linking

[`Silmaril.Wasm.Link.Relational.Thms`](../../Silmaril/Wasm/Link/Relational/Thms.lean)
exposes both declaration-level operations as `SetRel` input/output relations.
Core uses `ModuleTranslation.LinkSpec` with the provider namespace as its
scope. The component relation takes the package registry and the WAC document
as its two inputs.
`Core.link_iff` characterizes the existing validated binary GC linker by its
assembly recipe. `Core.checkedMerge_pair_sound` projects accepted two-module
`Binaryen.checkedMerge?` runs back to the original provider namespace while
keeping the resolved function indices and relocation. `Core.footprint` pairs
declarations with closed Core extern types before and after assembly. The
checked-merge projection covers the two-module case in the start-free GC
profile. Its converse would also need the named-program checks.

`Component.link_iff` characterizes the existing `Wac.ElabDoc` derivations by
`Wac.elabDoc` in a declared package registry. `Component.footprint` keeps the
residual imports, exports, aliases and instantiation arguments at their original
graph slots, with WAC kinds and interface identities. `Component.link_typed`
uses the existing WIT-shaped registry premise. This boundary ends at the
composition graph. Encoding a component, validating its binary and instantiating
it in a store are separate operations.

[`Checks.lean`](../../Silmaril/Wasm/Link/Relational/Checks.lean) reuses the Core
`seven`/`eight` link and the WAC name-inference fixture, and checks rejection of
a wrong namespace and a mismatched component argument.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Link.Relational.Checks'
```

This release targets Core-module files. The table above describes input and
optimization coverage for each tool.

## What the proofs mean

- Theorems cover successful **pure functions**: functions from inputs to results,
  without file input/output. Command-line parsing, file input/output and Lean's native compiler/runtime are
  outside those semantic theorems.
- Optimizer observations include initialization and **sessions**: sequences of
  exported-function calls that retain state between calls. Arbitrary external
  reads or writes of exported state need a separate contract.
- The execution contracts use a **closed host**, an environment with no host-function
  execution. Each API separately specifies its import-matching requirements.
- A **profile** describes implementation choices: floating-point NaN ("not a number")
  results, relaxed SIMD (vector operations with several permitted results), and
  whether memory or table growth can fail. It can allow several outcomes.

The optimizer defaults to **equivalence**: the same modeled initialization
circumstances and observable outcomes for the same call sequences, at the same
profile. Its explicit **refinement** mode restricts output outcomes to those allowed
by the input and preserves the existence of an outcome. **Trap insertion** permits
documented extra execution traps after matching earlier returned values; later calls
after that trap need not match. These policies have separate, restricted rewrites.
The merger proves behavior inclusion; outcome existence requires a separate
argument.

Terms used above:

- **WAT:** WebAssembly's readable module text.
- **Core module:** a unit of WebAssembly code. Imports request external definitions; exports make definitions available by name.
- **DCE:** dead-code elimination, which removes code that cannot affect the selected observations.
- **Silent start:** an initialization function checked to finish normally without changing persistent state.
- **Constructor:** initialization code; the evaluator supports its documented scalar assignment.
- **Trap:** a WebAssembly execution error, such as an out-of-bounds memory access.
- **Macro:** source shorthand expanded into supported Core syntax before validation.
- **Proof root:** a Lean module selected to build a tool's correctness theorems and their dependencies.

## Component and evaluator confidence ledger

This is a snapshot of evidence on `main` and on separate branches as of
2026-11-30. A theorem about one model or fragment is not a conformance claim
for the entire toolchain. The linked ledgers give the precise domains and open goals.

| Evidence on `main` | What is proved | What it does not establish |
| --- | --- | --- |
| [REF and IR byte reading](../../Silmaril/Wasi/Component/Accept/Ref/Bridge/Thms.lean), #709 (`532414bea`) | `bytesOf?_toRefVal`: the reference machine (REF) and the component IR read the same bytes from a converted value. | Agreement of acceptance languages or machine runs. |
| [Direct kernel memory run](../../Silmaril/Wasi/Component/Accept/Ref/Examples.lean), #707 (`bc74e4a5f`) | `hi_mem_direct` uses the direct `ByteArray` evaluator `acceptRun` with fuel `4000` to witness one accepting run for `"hi!"`. It uses the fixed `accept: func(list<u8>)` logging host, `core3 neverFail`, and `first.prof`. The conclusion is membership in the untyped `bytesSystemUntyped` (`Accepted`). | Default typed acceptance (`bytesSystem` / `AcceptedTyped`), uniqueness, all-outcomes agreement, termination of all runs, or equivalence of memory engines. |
| [Policy-parametric REF acceptance](../../Silmaril/Wasi/Component/Accept/Ref/Thms.lean), #802 (`feb9e3ce8`) | A successful finite `acceptRunWith` that records the bytes is sound for its `EnvPolicy` and the oracle's profile. For bytes that `decodeValid` accepts, the default system uses the typed policy and is contained in the untyped system. The linked host supplies `accept: func(list<u8>)`; no host waitable is ready. | Completeness of finite search, equality with the untyped language, or equivalence with the IR or arbitrary typed hosts. |
| [Decoder and start bridges](component-tests.md), #1020 (`568ec9b0c`) | `DecoderBridge.startAdequacyFrag` proves `Task.startAdequacyFrag` on `MultiImpFrag` using the unnamed `Binary.parseComponent`. `DecoderBridge.startAdequacyNamed_of_multiImpFrag` uses `parseComponentN b = .ok n` and requires `n.imports = hostIN`, P2 validity, `InFrag` and `MultiImpFrag`. Under the stated premises, a ready IR instantiation and a no-argument first-export play at `profile neverFail` yield a REF session with the same result and ordered host log at `first.prof` for the fixed logging host `f: func(x: u32)`. `starts_ref_of_ir'` gives the concrete `get` result `42` and log. | The general `Task.startAdequacyNamed` and `Task.startAdequacyChecked` goals remain open beyond the proved fragment. `paramname.wasm` refutes the original unguarded goal and falls outside the named import hypothesis. |
| [Quiet later-node failure](component-tests.md), #989 (`e39131465`) | For a valid P2 import-wired binary in `MultiImpFailFrag` with the fixed host import, quiet ready nodes followed by a quiet preparation or start failure at node `k ≥ 1` imply a REF instantiation trap under the bridge's `first.prof` and logging host. The guard does not require the successful-start fragment's `splitNodes` or `liftsCall` checks. | `Task.failRefWiredRest''` remains a hypothesis for the other cases. This proves neither general failure adequacy nor a broader successful-start theorem. |
| [Typed-host acceptance sessions](../../Silmaril/Wasi/Component/Accept/Ref/HostSession/Thms.lean), #805 (`363a097a2`) | `HLinked2.sessAccepted_iff`: under `HLinked2.Adequate` and `HostTyped g`, REF sessions and IR plays answered by the same host agree on the existence of a logged `accept` carrying the bytes, for every stated Core profile and component choice profile. | Arbitrary hosts, unfinished calls, or a general equivalence from component bytes to a game denotation. |
| [Well-typed jco adaptors](component-caveats.md#streams-async-and-jco), #1025 (`2441a12ba`) | Core 3.0 matching runs for the covered `memory.copy`, control and integer-store code with `CallsTyped`, `MemOk` and `CallsKeepMem`; the trap result also needs `CallsTrapCore`. The moving `cabi_realloc` shim agrees with allocation followed by a bounded copy when `alloc` returns one `i32`. | General adaptor correctness, including float loads/stores, or agreement with the full canonical ABI. |
| [Core ↔ SpecTec bridge](wasm-spec-bridge.md#bridge-matrix), #1027 (`f39e5bd24`, includes #1015 and #1024) | Two-way whole-step results on typed/plain Wasm 1.0 with aligned memories and `GoodV1`, at the top-level Wasm 2.0 `growB` domain, and on selected bounded Wasm 3.0 domains (up to configuration equality and Core's choices). Round 9 lifts 140 backward cases (74 `Step_read`, 66 `Step_pure`); the matrix gives the exact profile and host hypotheses. | Whole-step equivalence on all valid configurations. Backward rule lift and provenance, broader memory/SIMD and export/host coverage, and official validation and instantiation correspondence remain separate. |

### Evidence not yet on `main`

- **KMem evaluator.** [#796](https://github.com/hiloopai/silmaril-lean/pull/796)
  is open, with a conflicting head at `746b31b1`. The split-store proof and
  fixture build passed historically on `wip/wasm-796-reviewed-compatibility`,
  based on `e3434564594c5c646054e10bc594fabb7bfdbe6e`. That build covers only
  the [compatibility commit](https://github.com/hiloopai/silmaril-lean/commit/e7f9dc50fdf3dde6f96988e9f3f32686ee735d34).
  There, `hi_mem` carries a kernel-checked `KMem` run to the `ByteArray` REF
  engine (`core3 neverFail`) using `accepted_of_storeSim`, which transfers
  untyped `Accepted`. The result is `bytesSystemUntyped` membership for the
  same fixture, logging host and `first.prof` as `hi_mem_direct`. The default
  typed system (`bytesSystem` / `AcceptedTyped`) is outside this result.
- **Selected WAST corpus.** The open [#931](https://github.com/hiloopai/silmaril-lean/pull/931)
  was checked on its stacked base, which includes an earlier evaluator
  snapshot. The [pinned report](https://github.com/hiloopai/silmaril-lean/blob/6f8c669d1f008b4ff6979db10e048b6f24d01435/examples/wasm-wast/report.json)
  covers `WebAssembly/spec` revision `608711107b7f1edb13efd57b7d79b49477462d36`.
  It classifies **8,674 commands** as **8,620 proved**, 25 context and 29
  unsupported, with zero undetermined. The [pinned oracle record](https://github.com/hiloopai/silmaril-lean/blob/6f8c669d1f008b4ff6979db10e048b6f24d01435/examples/wasm-wast/oracle.json)
  records **8,626/8,626** Wasmtime 50.0.0 passes, covering the 8,620 proved
  commands and six native-only context actions. The historical replay rechecked
  script digests, rejected 16 wrong expectations, and passed five controls.
  This agreement covers the recorded assertions with the specified inputs.
  Universal equivalence to the official specification and agreement on arbitrary
  host logs are outside its scope.
  At the recorded branch head, follow the pins and replay commands in
  [the oracle guide](https://github.com/hiloopai/silmaril-lean/blob/6f8c669d1f008b4ff6979db10e048b6f24d01435/docs/projects/wasm-wast.md#the-ci-oracle-job):
  replay `verify --scripts`, `oracle --check`, and `regress`, and build
  `Silmaril.Project.WasmWast.Thms` with `lake build --wfail` for the kernel checks.

The WAST counts combine different kinds of evidence:

- **1,140 single-module deterministic commands** (1,025 `returns_only`, 115
  `traps_only`) start from valid, import-free modules and use `noHost`.
- **6,783 straight-line floating-point commands** (6,716 `returns_allowed_all`,
  67 `traps_all`, each with a separate `terminates_all` claim) use the local
  Core `Profile.spec` reduction with the specification's NaN choices. The
  results cover every `nd` and relaxed choice `r`. The modules are host-free,
  with no data or element segments or start function. The outcome claims
  supply a witness and cover every normal form. Termination of every run is
  established separately. Native replay observes one execution.
- **405 linked-host commands** include 199 `returns_only`, two
  `returns_matching`, 34 `traps_only`, 136 `unlinkable` and 34 `uninstantiable`.
  The scripts resolve registered exports and names from the concrete typed
  `Spectest.host`, check import types, and thread the store and host-call log
  across commands. A segment trap preserves earlier store effects for the next
  command and the failed instance stays out of the registry. WAST assertions
  check outcomes, and Wasmtime uses its own `spectest` host.
- **292 tool-level rejections** include 288 `validator_rejects` and four
  `decoder_rejects` on bytes produced by pinned wasm-tools. The project's
  `ModuleOk` and `Instantiate` are local transcriptions. Correspondence to the
  official validation and instantiation rules and the remaining whole-step
  bridge are separate obligations. The upstream text-to-binary tool is outside
  these theorems.

The deterministic execution rows use local Core reduction at `profile neverFail`
(canonical NaNs, nondeterministic mode off, growth fails only when impossible).
A passing `returns_only` or `traps_only` row gives a witness, agreement at
every normal form, and termination at that profile (`Reaches.always`). The
pinned corpus gives `scriptK` and `scriptKM` `100,000` steps per checked call.
`scriptHK` uses that bound for each host-free stretch and a separate fuel
counter of `100,000` for host-call continuation. Fuel exhaustion makes the
checker return `false` and is inconclusive about traps and divergence.

The next coverage step is to land the evaluator and WAST stack without losing
the typed-host, residual-store or negative cases. General component linking and
behavioral correspondence still need proofs for shared memories and tables,
canonical ABI options and resources, and the outstanding adaptor, stream and
async cases in the [component ledger](component-caveats.md).

### Reuse the intrinsic Core representation

[Context-indexed functions and modules](wasm-intrinsic.md) (#1170, `acc297f7a`)
already relate checked syntax to existing Core syntax by erasure and validity,
with existence of a lift for well-typed raw syntax, not a general executable
elaborator.
The [invocation theorems](../../Silmaril/Wasm/Execution/Core/Intrinsic/Invoke/Thms.lean)
(#1242, `b2e801d63`) give a singleton behavior set and exclude divergence for a
finite typed answer on a resolved, host-free integer direct call at `profile oracle`.
Fuel exhaustion gives neither result. Extend these representations and their
erasure, elaboration and execution bridges by fragment instead of adding a
parallel typed Core. A denotational comparison must agree on observations of
state, traps, divergence, host effects and permissible NaN and resource choices.
[Checked component declaration wiring](wasm-components.md#checked-declaration-wiring)
is a starting point for linking, not a component execution equivalence.

## Checked semantics and replay

The execution results below have different entry conditions and observations.
Start from the row that matches the input and the result you need to compare.

| Boundary | Checked result and scope | Entry point |
| --- | --- | --- |
| Core module and named export | The entry semantics takes resolved import addresses and runs allocation, segments, and any start before publishing the ready store. Finite invocation records the actual final configuration. The typed integer/local result has its own registration and typing premises. | [Core entry semantics](wasm-opsem-entry.md) |
| Intrinsic scalar Core | The checked erasure and execution bridges relate typed code to Core. Live integer instruction sequences have an exact lift on the covered slice. Behaviour-set equality for registered scalar calls uses the stated host and store premises. | [Intrinsic live lift](wasm-intrinsic-live-lift.md) · [Registered scalar denotation](wasm-intrinsic-denotation.md) |
| Component direct wire | `ComponentModel.operationalReaches_iff` matches a fixed scalar ABI outcome and exact mapped store in both directions, for a prepared, start-free direct wire. The finite Core run uses `Det.noHost` and unit labels. | [Terminal observation theorem](../../Silmaril/Wasm/Institution/DirectLiftTerminal/Thms.lean) · [Core adapter](operational-institutions.md#checked-model-connections) |
| Component calls with a typed host | `HLinked2.sessAccepted_iff` equates the existence of a logged acceptance for an adequate linked pair under a typed host. Other linking shapes, pending calls, and host-event traces have their own hypotheses and observation relations. | [Host session theorem](../../Silmaril/Wasi/Component/Accept/Ref/HostSession/Thms.lean) · [Component semantics](component-semantics.md#concrete-component-bridge-reference-machine-ir-and-canonical-objects) |
| Core memory | `load_step_iff` and `store_step_iff` describe exact one-page i32 accesses on the `ByteArray` profile, including out-of-bounds traps. `Memory.writeSlice_eq` gives a kernel-friendly implementation of the existing write operation. A different memory representation needs its own execution correspondence. | [One-page memory theorems](../../Silmaril/Wasm/Execution/Core/MemoryProfile/Thms.lean) · [Kernel memory guide](wasm-kernel-memory.md) |
| SpecTec agreement | The matrix records two-way whole-step results for stated domains of Wasm 1.0, 2.0, and 3.0. Validation, instantiation, and host coverage each have additional proof obligations. | [SpecTec bridge matrix](wasm-spec-bridge.md#bridge-matrix) |

The SQLite 3.54.1 WASI fixture quotes a pinned reactor as a Lean Core module.
For `sqlite3_libversion_number`, a kernel proof selects the actual exported
body and checks that its fuel-interpreter run returns `3054001` with the input
store and frame. The encoder replay checks canonical byte agreement. Separate
Node WASI tests execute both the original and canonical files and compare the
getter and a concrete SQL query. The kernel claim concerns the getter body.
[SQLite WASI replay and leaf proof](../../tools/sqlite-wasm/README.md#replay-and-leaf-proof)

The compiled varint helpers have a differential test for values, widths,
written bytes and the surrounding memory in the fixture. General agreement
requires a Core execution proof for the compiled calls under the stated memory
premises. [SQLite varint correspondence target](../../tools/sqlite-wasm-varint/README.md#correspondence-statement)

## Library entry points

[WAT quotations](wasm-wat.md) let Lean programs embed module text with `wat1!`,
`watLime!` and `wat3!`, plus instruction-list forms.

See the [versioned semantics guide](wasm-semantics.md) and the shared
[compiler API guide](compilers.md) for definitions and proof organization.

```mermaid
flowchart TD
  CLI["sil wasm commands / standalone executables"] --> IO["CLI parsing and file IO"]
  IO --> API["Pure toolkit functions"]
  API --> Codec["WAT and binary codecs"]
  API --> Opt["Binaryen IR and passes"]
  API --> Link["Module linking and invocation"]
  Opt --> Shared["Shared compiler contracts and translations"]
  Link --> Sem["Core execution and session observations"]
  Opt --> Sem
  Proof["Public theorem statements"] -. specify successful results .-> API
  Bodies["Proofs/ implementations and auxiliary lemmas"] -. establish .-> Proof
```

The solid arrows show calls or model dependencies. The dashed arrows show proof
relationships. File IO and argument parsing are outside the pure semantic contracts.

- [Contract inventory](../../tools/binaryen-lean/release-manifest.json): runtime and proof roots, theorem names and assumptions.
- [Compiler API](../../Silmaril/Compile/Category/Compiler.lean) and [pass API](../../Silmaril/Wasm/Binaryen/PassAPI/ModeCategory.lean): proven translations compose. An **IR** is an internal program representation; a **pass** transforms programs. A pass back into the same language model is an **endomorphism**, which need not be reversible.
- [Dependency pins](../../lake-manifest.json).
- [Optional source inventory](../../scripts/source-manifest.py): run
  `python3 scripts/source-manifest.py` to write an ignored local
  `SOURCE-MANIFEST.json` with SHA-256 hashes and sizes of tracked working-tree files.

## Compare with Binaryen

The [benchmark guide](wasm-benchmarks.md) describes paired measurements and their limits.

With Binaryen version_133 installed separately:

```sh
python3 tools/binaryen-lean/check-release.py --reference-bin-dir /path/to/binaryen/bin --report /tmp/wasm-reference-checks.json
```

These optional checks run the bundled codec and linking regressions with
upstream syntax validation. The benchmark guide covers upstream fixture sampling.

## License and references

- Original contributions use [MIT](../../LICENSE).
- Binaryen-derived material retains applicable Apache-2.0 terms; specification-derived
  material retains applicable W3C terms. Exact notices are under [NOTICES](../../NOTICES).
- [references.bib](../../references.bib) records citations, DOIs and artifact hashes in the custom `sha256` field.

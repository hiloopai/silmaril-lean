# WebAssembly

[All projects](../README.md)

[Tools and specification](#tools-and-specification) ·
[Execution and logic](#execution-and-logic) ·
[Binary and text formats](#binary-and-text-formats) ·
[Components and certificate checkers](#components-and-certificate-checkers)

## Tools and specification

For hands-on examples, see [WAT quotations](../wasm-wat.md), the
[Binaryen tools](../wasm-binaryen-tooling.md) and [benchmarks](wasm-benchmarks.md).

- **[WebAssembly](wasm.md)** — Seven native tools, binary/text models, execution models and
  scoped transformation proofs.
- **[Wasm catalogue](wasm-catalog.md)** · [spec library](../wasm-spec-library.md) — Every
  Wasm semantic model with its proved relations to Core 3.0, the institutions over them, the
  verified checkers and programs written in Wasm (LRAT, Farkas, acceptors, the specification
  library), the x86-64 emulators in Wasm, the tools and the bridges, each marked as module-,
  byte- or test-level evidence.
- **[Wasm confidence](wasm-confidence.md)** — Implementation-to-specification bridges, the
  WAST slice denominator and skip reasons, theorem strengths, and the external-oracle trust
  boundary.
- **[SpecTec](../spectec/README.md)** · [divergences](../spectec-divergences.md) ·
  [whole-step bridge status](wasm-spec-bridge.md) — The Wasm 1.0, 2.0 and 3.0 specifications
  read from SpecTec's IL into Lean, patches, a surface-language fragment, grammar institutions
  and simulations with the Core semantics.
- **[WAST rows](../wasm-wast.md)** — Selected WebAssembly specification tests as kernel-checked
  problem rows, including linked scripts with a typed host, with unsupported commands reported
  separately and a pinned Wasmtime oracle.

## Execution and logic

[Run Forth on WebAssembly](../forth/wasm.md) with a fixed Core module or
component, supply a dictionary module or call exported Wasm functions from Forth.

The [execution models](../wasm-semantics.md) and [syntax profiles](wasm-profiles.md) explain
the differences between Wasm versions. For x86 emulation, see
[Machines and systems](../systems/README.md#instruction-sets-and-processes).

- **[Wasm institutions guide](wasm-institutions-guide.md)** — Defining a logic from an
  observational semantics, comorphisms and borrowing, typed logic graphs, and the Wasm, game,
  SpecTec, trace-specification and atlas institution families, as compiled examples; the scope
  of the core-module and component institutions and the missing edge between them.
- **[Wasm institutions](wasm-institutions.md)** — The module-level Wasm logic graph: the
  generic construction from observational semantics, session and entry logics of Core and
  Binaryen IR modules, reduction semantics versus game semantics, modules versus components,
  borrowing along every path, and the current institution API.
- **[Wasm function-level institutions](wasm-fn-institutions.md)** — Institutions for
  functions and code segments within a module: focus on one function, a set, all functions or a
  hole; partial models of the other functions and monotonicity in information; peephole transfer
  theorems; fragment, SSA and Binaryen IR body languages; wasm-merge as amalgamation; segment
  rewrites grounded in the Core semantics.
- **[More Wasm](../wasm-wasi.md)** — WasmFX and asyncify on it, the unified and deterministic
  semantics, Wasm games and institutions, program logics, version models, wasmi and OCaml
  models, WASI preview 1/0.2/0.3 theories and adapters, a networking stack, and the component
  registry shapes.
- **[Wasm extras](../wasm-extras.md)** — The SpecTec meta-theory and the SpecTec Lean 4 backend
  model, Iris program logics for Wasm and WasmFX, WASI theories over the x86 process models, the
  Wasm components registry and the WASI 0.3 Rust example components, and more Wasm tools.

## Binary and text formats

- **[Wasm binary read-back](wasm-binary-readback.md)** — Completeness of the Core 3.0 decoder
  for the specification's binary grammar (every encoding form, within a 50 000-locals limit),
  exactness with soundness, read-back and injectivity of the certified encoder, canonical
  binaries, and the contract for compiler outputs and subset embeddings.
- **[Core WAT read-back](wasm-wat-readback.md)** — Statement forms of the lexical (L0) and
  syntax (L1) read-back layers of the canonical Core WAT renderer, their per-production
  contracts and the open parallel tracks (byte escapes, quoted identifiers, floats,
  memory/vector instructions, parser and printer layers).
- **[Wasm continuation syntax](wasm-continuations.md)** — Explicit typed stack cuts, exact
  Core read-back, and a Binaryen layer-D erasure square.
- **[Intrinsic Binaryen fragment](wasm-binaryen-intrinsic.md)** — Folded expression syntax,
  exact agreement with Core lowering, and commuting Core-backed observations.
- **[Wax Core Fragment](wasm-wax.md)** — A named subset of the Wax syntax for WebAssembly
  (ocsigen/wax 0.3.0): AST, strict UTF-8 byte and string parsers, lowering to Core 3.0,
  certified binary and WAT outputs, differential tests against the reference compiler and
  wasm-tools.
- **[Wax fragment inclusion](wasm-wax-fragment-inclusion.md)** — The Wax Core Fragment as a
  checked subset of full Wax: an executable AST inclusion with a partial retraction, its kernel,
  out-of-fragment witnesses, and parser and lowering commutation statements.
- **[Wax conformance](../wasm-wax-conformance.md)** — A versioned corpus of 410 Wax 0.3.0
  sources in 18 feature families (strict UTF-8, literals, defaults, control, GC, strings,
  memories, tables, exceptions, stack switching, SIMD, threads, conditional compilation, hints,
  custom descriptors) with the pinned reference compiler's committed baseline, independent
  wasm-tools validation and WAT round trips, declared tool limits, and a runner for any other
  Wax compiler with strict expected-failure lists.
- **[Wax decompiler](../wasm-wax-decompile.md#lean-implementation)** — Wasm to Wax
  (ocsigen/wax 0.3.0) from abstract syntax or bytes: certified decoding with exact rejection
  classes, the loss policy and staged round-trip claims.
- **[Wax decompiler names](wasm-wax-names.md)** — Reading the Wasm `name` custom section
  (Core 3.0 and extended subsections) as optional metadata, with stated acceptance,
  skipped-subsection classification and soundness against the spec grammar; verified Wax
  identifier selection and freshening (keywords, namespaces, labels, index recovery).
- **[Wax decompilation conformance](../wasm-wax-decompile.md)** — Wasm binaries decompiled to
  Wax and recompiled, and Wax sources compiled, decompiled and recompiled, against the pinned
  reference: byte and normalized round-trip levels, name and custom-section preservation,
  fixpoints, independent wasm-tools validation, valid non-canonical encodings and malformed
  inputs written byte by byte, and a cross-checking runner for any other decompiler.

See also [Wax SIMD typing and lowering](../wasm-wax-full-simd-lane.md).

## Components and certificate checkers

- **[Wasm components](../wasm-components.md)** — The component model (codec, validator,
  reference machine, streams), WIT, jco and WAC work-alikes, the component and generator
  subcommands of `wasm-tools`, the CLI specification API and the generator API.
- **[Abstract component semantics](component-semantics.md)** — Generic games, trace models
  and state machines with determinism, erasure and bisimulation results, the bridge to the
  `E ↠ F` strategies, and the staged roadmap toward startup, linking, full abstraction, async
  and HTTP.
- **[Component tests](component-tests.md)** — Component binaries whose instantiation-time
  behaviour (start functions, the ordered import trace, whole-instantiation traps, export values
  after instantiation) is stated by test shapes and proved in the kernel over the lowered bytes,
  with the reference machine run on the components `decodeRef` reads from the same bytes, a
  proved structural bridge between the two readings of any binary (core instantiations; wiring,
  imports and exports in a decidable fragment; behavioural equivalence open), and wasmtime as a
  pinned oracle.
- **[Acceptor kit](acceptor-kit.md)** — The shared layers of the certificate-checking
  acceptor components: the verified `cabi_realloc` builder and its bump-allocator instance,
  canonical-ABI read contracts, call rules and instance facts, the bridge from a checker's Core
  soundness to component soundness, and the byte linkage for every list component; with a
  checklist for adding a checker.
- **[Accepted inputs](accepted-inputs.md)** — Byte languages (Mathlib `Language UInt8`, CSLib
  acceptors, `KBytes` and other bytes-like types), soundness and completeness of acceptor sets,
  simple WIT types interpreted as Lean types, and the inputs accepted by core modules
  (`accept(ptr, len)`, `i32`, `i64`) and components (imported and exported `accept`) with the
  equivalences that preserve them.
- **[Handle-based tree acceptors](handle-acceptors.md)** — Trees accepted through `i32`
  handles: writer (constructor) and reader (inspection) APIs with
  trap/ignore/default/typed-error/arbitrary/UB policies, sentinels, fixed environments, combined
  sessions, parsing sessions with cursors; S-expression, dotted, binary and tagged-AST families;
  patterns and encodings; the link to core Wasm instance plays and reader checker modules.
- **[Consequence protocols](consequence-protocols.md)** — Components as consequence checkers:
  four `check`/`axiom`/`assert`/`assume` protocols with explicit observation boundaries, reset
  epochs and update policies; existential acceptance kept apart from the SZS status of the
  execution model; specification empty, silent and membership checkers; an interpretation
  matrix.

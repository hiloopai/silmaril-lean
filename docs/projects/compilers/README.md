# Programming languages and compilers

[All projects](../README.md)

[Source languages](#source-languages) ·
[Compilation and validation](#compilation-and-validation) ·
[Intermediate representations](#intermediate-representations) ·
[Functions and regions](#functions-and-regions)

## Source languages

See the [Forsp](../forsp/README.md), [Forth](../forth/README.md) and
[Lisp](../lisp/README.md) projects for interpreters and translations between languages.
The [Forth compiler guide](../forth/semantics.md) covers finite Forth to λSSA,
recursive λSSA and λRTL to Forth, and effectful Forth to Forsp.

For syntax and implementation details, see the
[Rust syntax inventory](rust-syntax-coverage.md) and the
[closed Python integer fragment](python-core.md).

- **[C semantics (Cerberus)](cerberus.md)** — A Lean port of the Cerberus C semantics: C
  frontend, Cabs and typed Ail, Core dynamics and memory models, the Ail-to-Core elaboration
  with correctness theorems for restricted sources, the Core institution, and the `cerb-lean`,
  `ail-lean`, `core-lean`, `core-elab` and `cfront` tools.
- **[Compact C](compact-c/README.md)** — Inspect and check signed-int, scalar, layout/pointer
  and kinded-template fragments; exact S-expressions, shared flow laws and scoped Ail/Core
  evidence.
- **[Rust semantics (RustBelt, Stacked Borrows, Tree Borrows)](rust-semantics-coverage.md)**
  — Citation-to-Lean coverage matrix and dependency-ordered implementation plan for RustBelt
  (POPL 2018), Stacked Borrows (POPL 2020), and Tree Borrows (PLDI 2025) against pinned papers,
  Coq/Rocq artifacts, Miri, `iris-lean`, and landed Lean slices.
- **Starlark** · [Scalar semantics](starlark.md) · [Collections](starlark-lists.md) ·
  [Functions](starlark-functions.md) · [Built-ins](starlark-builtins.md) ·
  [Modules](starlark-modules.md) — Exact scalar operations, mutable collections, loop
  cleanup, lexical and universal built-in calls, and finite-manifest module loading.
- The [Python SOS proposal](python-sos.md) describes a first core semantics slice, its
  operational institution, and the coverage and refinement proofs for feature-restricted
  profiles. The [implementation and acceptance plan](python-sos-acceptance.md) tracks the
  remaining Python, SOS and Wasm proof boundaries.

## Compilation and validation

[Open the Compiler Explorer](../compiler-explorer.md#open-the-explorer) to browse checked
examples. For Wasm tools, see [WebAssembly](../wasm/README.md).

- **[Compiler foundations](compilers.md)** — Semantic contracts, passes, checked
  transformations, translations and compiler categories.
- **[C compiler](ccomp.md)** — `ccomp`'s IRs (Mir, RTL, Lir), behaviours and refinement,
  passes and validators, x86-64 and RV64 back ends, stage contracts, verified Core fragments,
  the C semantics ladder and the native x86-64 compiler, arriving in waves.
- **[C to x86, segment by segment](../compiles-to.md)** — Program points between a C function's
  Cerberus Core and its machine code (DWARF line table and frame slots), segment goals with
  generic `-O0`/`-O2` segment theorems, the bridge to `c.compiles_to`, the `c-tv` generator and
  three examples at `-O0` and `-O2`.
- **[System V translation validation](../sysv-tv.md)** — Function-by-function shapes: a placed
  x86-64 function implements a C function (Cerberus meaning) or a specification, lifts to an IR,
  IR-to-C correspondence, their composition, and several builds of one source; a worked example
  at `-O0` and `-O2`.

## Intermediate representations

The [IR registry](ir-registry.md) maps the representations. For a worked optimization, see
[conditional constant propagation on a loop](rice-loop-sccp.md).

- **[SSA calculi and λRTL](../../ssa/guides/ssa.md)** — The let family, λSSA, λRTL with loops, versioning,
  nameless presentations and institutions; a flat CFG with a sound validator; the SSA-form
  machine RTL with its λSSA translations.
- **[Instruction selection](instruction-selection.md)** — LLVM SelectionDAG and GCC GIMPLE to RTL,
  with checked 32-bit rules, CFG execution laws and portable records.
- **[RVSDG](rvsdg/README.md)** — Typed primitives and multi-way γ regions, numbered
  graph/term round trips, and agreement of their operational semantics.
- **[Sea of Nodes](sea-of-nodes/README.md)** — Source-to-Lean coverage inventory for Click’s
  thesis and papers, the Simple tutorial, and planned SSA, RVSDG and MLIR proof slices.
- **[Program Expression Graphs and Peggy](peggy.md)** — Typed graph construction, loop
  guards, the printed guard counterexample, and the Peggy formalization roadmap.
- **[MLIR-style scalar SSA](mlir.md)** — Typed modular arithmetic and an isolated
  single-block region, with checked lowerings to LambdaSSA and LetIter.
- **[Typed MLIR function modules](mlir-function-modules.md)** — Body-parameterized function
  declarations and ordered modules with typed translation and lookup laws.

## Functions and regions

- **[Region extraction](region-extraction.md)** — Raw and lawful region relations, first-exit
  semantics and gluing, semantic queries, typed binary adapters, conservative x86/Wasm
  candidates and a raw-relation institution; explicit operational and coverage limits.
- **[Function relations](function-relations.md)** — Machine-independent decomposition, call
  graphs, indexed effects and room institution; certified direct ELF graph projections and a
  conditional x86 operational adapter.
- **[Function bags](function-bags.md)** — Scoped typed ports, witnessed linking and
  flattening, and finite trace validation across body representations.
- **[Typed module translation](module-translation.md)** — Signature-indexed bodies, finite
  interface checks, reachability-aware simulation lifting and tagged body families.

# Silmaril documentation

Browse the **[project index](projects/README.md)** to find a model, its checked results,
examples and remaining proof obligations. The [Silmaril Explorer](https://silmaril.autoresearch.inc/)
shows the project's problems and evidence.

## Working with the library

- Set up a [development environment](development.md) and run the [checks](ci.md).
- Read the [library design](design.md), [contributing rules](../AGENTS.md) and
  [coding conventions](conventions/README.md) before adding a topic.
- Learn with the [Cambridge courses](courses/cambridge.md) or
  [try the Wasm tools](projects/wasm/wasm.md).
- Use the [project records guide](projects/tools/silmaril-projects.md) to register artifacts and
  problems. Look up source citations and hashes in the [bibliography](../references.bib).

## Reference guides

- **[Static single assignment](ssa/README.md)** — Neel Krishnaswami’s SSA calculi, native translations and concurrent memory models.
- **Parsing and literals** — [Parsing index](formats/parsing-index.md),
  [format languages](formats/languages.md), [JSON and jq](formats/json/README.md),
  [Unicode](formats/unicode-encodings.md), [byte literals](byte-literals.md) and
  [encoded literals](encoded-byte-literals.md).
- **Content addressing** — [DASL, AT Protocol and Git](content-addressing.md).
- **Data structures** — [Measured sequences](persistent-measured-sequence.md),
  [ropes](normalized-ropes.md), [n-ary payloads](nary-normal-form.md) and
  [disjoint sets](per-union-find.md).
- **Logic and semantics** — [Acceptance](accept.md), [guarded e-graphs](guarded-egraph.md),
  [Nelson–Oppen combination](nelson-oppen.md), [undefined values](undef-sets.md) and
  [bottom-tagged choices](undef-nset-bot.md).
- **Processes and machines** — [Linux process layer](LPSProcess.md),
  [RISC-V](RiscVLPS.md), [x86-64](x86.md), [simulator ABI](wasm-sim-abi.md),
  [SHA compression](Sha256CompressionProcess.md) and [LPS release notes](releases/process-lps-v0.1.md).
- **Science and visualization** — [Time, numerics and geography](projects/numerics/README.md)
  and the [Vega-Lite catalog](vega-lite-catalog.md).

## Schemas and test data

- [Project records schema](schemas/silmaril-records.v0.2.schema.json)
- [CAS test vectors](schemas/silmaril-cas-golden-vectors.v1.json)
- [Wasm acceptor suite schema](schemas/wasm-acceptor-suite.v1.schema.json) and
  [benchmark guide](projects/wasm/wasm-benchmarks.md)

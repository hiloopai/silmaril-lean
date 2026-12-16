# Projects

Choose a topic for project guides, checked results and work still planned.

- **[WebAssembly](wasm/README.md)** — Core semantics, WAT and Wax, Binaryen, WASI and components.
- **[Programming languages and compilers](compilers/README.md)** — C, Rust, Python and Starlark, compiler passes, SSA and graph representations.
- **[Static single assignment](../ssa/README.md)** — Source revisions, calculi, checked translations, separation logic and concurrency.
- **[Forsp](forsp/README.md)** — Stack programs with lexical closures, self-interpretation and compositional semantics.
- **[Forth](forth/README.md)** — [Dialects and stack types](forth/dialects.md), [semantics and compilers](forth/semantics.md), and [Wasm modules and components](forth/wasm.md).
- **[Lisp](lisp/README.md)** — A small Lisp with a guest evaluator and a proved interpreter in Forsp.
- **[Machines and systems](systems/README.md)** — Instruction sets, Linux processes, ELF, memory, containers and network protocols.
- **[Logic and proof systems](logic/README.md)** — Institutions, calculi, temporal logic, proof checkers and solvers.
- **[Automata and computability](computability/README.md)** — Formal languages, pushdown systems, Turing machines and complexity bounds.
- **[Data formats and storage](formats/README.md)** — Text and markup, codecs, cryptography, collections and content-addressed storage.
- **[Databases and analytics](databases/README.md)** — Relational models, SQLite, Redis, Arrow, Parquet and time series.
- **[Time, numerics and geography](numerics/README.md)** — Calendars, clocks, floating point, satellite navigation and spatial models.
- **[Tools and courses](tools/README.md)** — Silmaril project records, the Explorer, command-line interfaces and Cambridge courses.

Each topic folder has a `README.md` and its guides. Some guides and fixtures retain their
original paths for use by tools. The topic indexes link to them in place.

All projects share the root `Silmaril` library. Run `sil --help` to list the implemented tool
families. When adding a project, link its guide from the relevant topic. Include definitions,
theorem statements, examples, build commands, source citations and assumptions.

See the [documentation home](../README.md) for setup, library conventions and reference material.

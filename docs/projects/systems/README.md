# Machines and systems

[All projects](../README.md)

[Instruction sets and processes](#instruction-sets-and-processes) ·
[Memory and calling conventions](#memory-and-calling-conventions) ·
[Concurrency](#concurrency) ·
[Network protocols and services](#network-protocols-and-services)

## Instruction sets and processes

Start with [Linux process semantics](process.md) for x86-64 and RISC-V, or the
[BPF guide](../bpf/README.md) for filter semantics. Related models include
[ACL2 x86isa](acl2-x86isa.md) and [Maurer machines](../../maurer-machines.md).
The Sail guides cover [source typing](sail/sail-source.md), [records](sail/sail-records.md),
[kinds](sail/sail-2017-kinds.md) and [effects](sail/sail-2017-effects.md).

- **[Compositional ISA](compositional-isa/README.md)** — Typed register layouts and x86-64
  and RV64I fragments, fixed-schema architecture categories, fetched x87 `FCHS`, finite
  block paths and looping regions, memory request logs and finite SC-to-TSO simulations.
  Related numeric guides cover exact values and binary floating point.
- **x86-64 machines and processes** · [x86 machines](../../x86.md) · [x86 processes](x86.md)
  — User-mode machines (`Ext` to `Str9`, `Sse9`, `Atomic9`), function contracts, segment VCs,
  block certificates, a separation logic, the loose specification and x86 institution, static
  linking, memory models, the ELF ladder proofs, and the process slice.
- **[AArch64 user-mode integer core](aarch64.md)** — A handwritten model of 18 Armv8.0 integer
  instructions of user programs, with rules proved to agree with its step function, three
  compiled C functions proved to return their specified values, litmus tests, and a replay of
  tests recorded on an Apple M1 Pro.
- **[Dynamically linked processes](dyn.md)** — An x86-64 process linked against glibc 2.39
  with library functions as atomic contract steps, the C runtime, block certificates, library
  modules, the program API with standard executables and their tactics, and hello world, `cat`
  and an adder for gcc and clang.
- **[x86-64 emulators in Wasm](wasm-sim.md)** · [ABI](../wasm-sim-abi.md) ·
  [reduction](../wasm-sim-reduction.md) — x86-64 simulators written in WebAssembly (`x86-g.wat`,
  `x86-m.wat`, tested against the host CPU), the `Sim` region's simulations and transfer
  theorems, the certified G translator from an x86-64 register fragment to Wasm methods with its
  instantiated module, System V wrapper and dispatch loops, the first proofs about the shipped
  simulator code, and the `wasm-sim` harness that reduces x86 problems to Wasm problems.
- **[Effects of x86 code](effects.md)** — CFG certificates of x86-64 functions decided over
  their bytes, call graphs, the most general process around an image, and effects read off the
  reachable nodes (system-call sets, `no_spawn`, imports).

See also [SQLELF row shapes](../sqlelf.md) and [SHA-256 process demonstrations](../sha256sum.md).

## Memory and calling conventions

- **[ELF files](elf.md)** · [staged API](elf-staged-api.md) · [reader](elf-reader.md) ·
  [process map](elf-process-memory-map.md) — ELF64 little-endian architecture map:
  `Formats.ELF` bounded readers, header slice, `ET_REL` object/linker, and lossless `Ast`/`Cst`
  trees alongside the `Silmaril.Elf` metadata AST, staged/per-part kernel checkers, ld.so symbol
  lookup, facts, problem shapes, and loading models.
- **[Calling conventions](abi.md)** — Calling conventions as institution comorphisms (System
  V AMD64, Microsoft x64), cross-ABI thunks and link compatibility, and x86 function contracts
  as System V and FFI certificates.
- **[System V AMD64 ABI](systemv-abi.md)** — Argument classification and call planning for C
  types, native layouts of the Cerberus types, typed FFI contracts, real compiled examples.
- **[Data layouts](data.md)** — C struct layouts under LP64/ILP32 data models, byte lenses
  with frame lemmas, bit specifications, glibc malloc structures checked against DWARF;
  separation-logic cells, lists, bitmaps and boundary tags.
- **[C library contracts and allocators](alloc.md)** ·
  [classifying libc specs](../../libc-classification.md) — The contract institution of C library
  signatures (allocator chain, stdio, tensor), the allocator signature hierarchy and its
  POSIX-safe contract over ELF shared objects, a concrete loading model with named import
  contracts, and the problem shapes.
- **[glibc's allocator](ptmalloc.md)** — A layered model of glibc's ptmalloc (algorithm, byte
  representation, x86 block simulations, per-version pins) and the unconditional end-to-end
  theorems for the tcache paths of glibc 2.39's `malloc` and `free`.

## Concurrency

See [SPARC TSO](sparc-tso-pomsets.md) for a memory model and
[multithreaded validation](../../mt-validation.md) for experiments.

- **[Labelled pomsets](../pomset-core.md)** — Finite prefixes, order embeddings
  and [finite and infinite machine executions](../pomset-runs.md).
- **[The Leaky Semicolon](pwt.md)** — Predicate transformers, statement semantics,
  sequencing laws and [finite observations with a bounded RC11 comparison](pwt-observations.md).
- **[Finite concurrent traces](concurrent-traces.md)** — Swap congruence, trace monoid,
  saturated word languages, renamings and synchronization observations.
- **[Multicore VM](multicore-vm.md)** — Current-thread transitions, exact finite schedule
  correspondence, and an executable register machine with spawn.

## Network protocols and services

- **[HTTP](http.md)** — RFC 9110 semantics and RFC 9112 HTTP/1.1 parsing and framing; RFC
  9113 HTTP/2 frames, settings, flow control, stream states and field validity; RFC 7541 HPACK;
  the roadmap to full HTTP (HTTP/3, caching, cross-version and security properties).
- **[HTTP/3 and QUIC](http3.md)** — QUIC stream layer (RFC 9000: varints, frames, stream
  states, flow control, reassembly, an abstract stream service with a reference instance);
  HTTP/3 frames, streams and messages (RFC 9114); QPACK (RFC 9204); capsules and datagrams (RFC
  9297); extended CONNECT (RFC 9220); WebTransport over HTTP/3 (draft -17).
- **[WebSockets, upgrades and TLS on the wire](websocket-tls.md)** — RFC 6455 framing,
  fragmentation, closing handshake and the opening handshake over HTTP/1.1; HTTP Upgrade and RFC
  2817; CONNECT and extended CONNECT (RFC 8441/9220); connection setups under an active
  attacker; the TLS record header, ALPN and registry identifiers mapped to algorithms.
- **[UDP](udp.md)** — Socket-level UDP over an explicit packet network (loss, duplication,
  reordering, off-path injection as environment choices) with exact trace characterizations and
  port isolation; the UDP institution (satisfaction condition, reliability sentences proved to
  fail); QUIC DATAGRAM frames and HTTP/3 datagrams over UDP, conditional on a parameterized
  packet-protection integrity hypothesis.
- **[HTTP servers](http-servers.md)** — One framework for HTTP servers on any platform: the
  server institution over request/response traces (overlapping requests, connections) with
  atomic, linearizable (shown equal to Herlihy–Wing), sequentially consistent, per-connection
  and in-order readings, refinement as trace inclusion, linearizability translated along
  morphisms (both ways when responses map onto), connection events with graceful close, one
  fresh-instance-per-request model, and liveness of the atomic-handler and pipelining servers
  under fairness (with fair runs shown to exist); `wasi:http` proxy components read as servers,
  with hello, route, echo and a header-reading greeting proved for every host (hello, route and
  the greeting also live over a fair host) and run against `wasmtime serve`; a denotation of the
  components' core modules (a core fragment with the canonical ABI of the imports), under which
  the hello module is proved to run its body; state models (component state, files the server
  alone edits, shared files), every result restated as a core sentence, with file-backed store
  and static file server components over `wasi:filesystem` run under `wasmtime serve`, the store
  proved to refine the file store and the key-value store and to be linearizable on keys nobody
  else touches; a survey of Wasm HTTP frameworks (checked against pinned releases) and server
  formalizations; the process, container and CGI/WAGI instances, HTTP/1.1 framing round trips
  with interim and close-delimited responses, socket events read off the Linux process model
  (also by timing), and hello compared end to end between a component and a Linux server loop
  run under the process model's socket semantics.
- **[Containers](containers.md)** — Container images as verification targets:
  content-addressed stores with integrity and binding kept apart, flat and layered images and
  shapes, environment events and restricted profiles (vsock-only, TCP-only, UDP-only, network,
  network and Unix sockets), behaviours with safety, partial and total correctness, divergence,
  blocking and noninterference kept apart, pluggable runtime models over pluggable machine
  semantics (undefined behaviour as explicit runs, thread creation undefined under the first,
  sequential machine; kills, enforcement, assumptions), verification preconditions that always
  include "no undefined behaviour" on contents with representability as an obligation, no-op,
  crash, HTTP and vsock fixtures under an explicit small runtime model, the bridge to the server
  platforms, the behaviour institution; a restricted Linux process semantics adapter, a
  restricted OCI reader with checked SHA-256, and the first real fixture (a static no-op ELF in
  a deterministic OCI image, proved under LPS and tested under Docker); the plan for ELF images,
  Nitro Enclaves, Redis and Kubernetes.

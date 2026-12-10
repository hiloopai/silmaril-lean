# Compositional ISA

## Checked guides

Start with register fragments to describe one instruction. The execution guides
compare steps at three different boundaries — a fetched instruction, a path
through a decoded image and a sequence of memory requests. The numeric guides
specify values and arithmetic independently of any instruction set.

### Registers and instructions

- [Register fragments](register-fragments.md) use split register frames and
  instruction reindexing to compare state transitions. The guide covers
  partial and relational steps, undefined behavior, joins, addresses and
  [composition of simulations][sim].
- [Register layouts](register-layout.md) give cells typed names and treat
  aliases as views of one cell. [Renaming][layout] and [footprint widening][footprint]
  lift local updates to larger register files.
- [Architecture fragments](arch-fragments.md) [promote local steps][arch]
  to the whole state. The register-only examples cover x86-64 `ADD`, `ADDSS`,
  VEX.256 `VPXOR`, unmasked EVEX.512 `VPXORD` and `FCHS`, and RV64I `ADD`,
  `ADDI` and `ADDW`.
- [Architecture categories](architecture-category.md) compare whole-state
  steps in `SemanticArch M`. For a fixed schema and lawful outcome functor,
  `ArchOver S M` also requires footprint inclusion and agreement after
  widening. [`ArchOver.schemaHom_naturality`][category] relates the layout
  and whole-state maps.

### Execution

- [Fetched x87 FCHS](arch-fragments.md#fetched-fchs) connects executable
  `D9 E0` at RIP to one step of the x86 feature machine. With disjoint decoders
  including x87, [`Fchs.step_eq`][fchs] accounts for a missing feature,
  a fragment fault or retirement with RIP advanced by two and memory unchanged.
  With x87 enabled, ES clear and ST(0) occupied, `step_neg` flips the sign
  bit and negates the decoded double-extended value.
- [Blocks and regions](blocks-and-regions.md) compare certified paths and
  routed regions with PC dispatch over a fixed decoded image.
  [`regions_split`][paths] preserves finite exits, terminal and stuck
  prefixes, and the observable words of [infinite internal runs](blocks-and-regions.md#stuck-prefixes-and-infinite-executions)
  when regrouping paths. Internal transfers must renew admission.
  Rank descent is optional and rules out divergence.
- [Sequential logging](memory.md#one-thread-with-reads-writes-and-fail)
  records typed requests and replies. For a total deterministic handler,
  [`run_erase`][logged] recovers the original result and final state. In the
  Sail V2 byte example, a thread reads 7, writes 7 and then fails on an
  unmapped read. The write persists and the log retains all three exchanges.
- [Shared memory](memory.md#shared-memory-under-sc-and-x86-tso) uses a
  scheduler that advances one request at a time. Sequential consistency (SC)
  admits the byte handler's reply and successor for every read, including
  an abort, and for a store exactly when the byte is mapped.
  [`Interleaving.sc_to_tso`][byte] lifts each finite SC schedule on the x86
  interface to x86 total store order (TSO). It preserves thread-labelled
  exchanges and residual computations, with empty buffers at both endpoints.
  This inclusion is one-way.

### Numeric values and arithmetic

- [Arm and RISC-V vector math](arm-rvv-math.md) describes logical lanes,
  predicates and permitted inactive results for AdvSIMD, SVE and RVV.

- [Exact values](exact-values.md) provide arbitrary-precision dyadics and
  finite decimals. Each type's `ofRat?` succeeds exactly on the rationals
  it can represent. [`Dyadic.toDecimal`][exact] embeds dyadics in finite
  decimals, preserving ring operations and both rational and real values.
- [Binary floating point](floating-point.md) provides `Binary16/32/64/128`,
  `BFloat16` and `Float8E5M2`. Decimal literals round once from exact
  rationals. Addition, subtraction, multiplication and division support
  explicit rounding directions. [`Binary.deliver_spec`][binary] proves that
  the decoded result and flags satisfy `Std.Deliver`. Rounding toward the
  two infinities brackets each rational input within the finite range.

## Design notes and roadmap

- [Renamed cells](architecture-category.md#later-extension-to-renamed-cells)
  need structural arrows between different schemas.
- The [RV64 split and branch](blocks-and-regions.md#a-split-in-rv64) still
  needs an ISA-specific proof.
- [Non-atomic blocks and regions](memory.md#memory-along-blocks-and-regions)
  must preserve every permitted scheduling point, even inside instructions,
  and keep locked operations indivisible. Connecting whole programs to
  [Sail handlers](memory.md#lowering-a-supported-part-of-sail) remains open.
- [x87 arithmetic](arch-fragments.md#fetched-fchs) still needs a typed
  double-extended format and proofs relating rounded operations to real
  arithmetic, precision control, exception flags and NaN selection.
- The [floating-point coverage matrix](floating-point.md#coverage-matrix)
  tracks remaining typed operations, IEEE decimal formats, low-precision
  policies, NaN quotients and subtypes, integer boxing and agreement with
  ISA and Wasm semantics.

[sim]: ../../../../Silmaril/Machine/RegisterFragment/Sim/Thms.lean
[layout]: ../../../../Silmaril/Machine/RegisterLayout/Thms.lean
[footprint]: ../../../../Silmaril/Machine/RegisterLayout/Footprint/Thms.lean
[arch]: ../../../../Silmaril/Machine/ArchFragment/Arch/Thms.lean
[category]: ../../../../Silmaril/Machine/ArchFragment/Category/Thms.lean
[fchs]: ../../../../Silmaril/Machine/ArchFragment/X86/Fchs/Thms.lean
[paths]: ../../../../Silmaril/Machine/Block/Paths/Thms.lean
[logged]: ../../../../Silmaril/Machine/MemInterface/Logged/Thms.lean
[byte]: ../../../../Silmaril/Machine/MemInterface/Logged/Byte/Thms.lean
[exact]: ../../../../Silmaril/Numeric/Exact/Thms.lean
[binary]: ../../../../Silmaril/Numeric/Ieee754/Thms.lean

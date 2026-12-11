# Refinement of SQLite request programs

`refinement_iff` proves that translating admitted request programs to the
two fixed p-code entry points for the codec and the fixed length image
preserves **and reflects** the order on complete observations. No
simulation or ISA agreement is a premise. Start with the
[definitions][defs] and [theorem header][thms]. Names below are in
`Silmaril.Machine.Ghidra.Varint.Monotonicity`.

## Order and observation

The direction follows the finite behavior component of
[`HasOpSem.Refines`][order]. `RefinesOn d impl spec` means that for **every**
initial state and layout satisfying `d`, each complete observation possible
for `impl` is also possible for `spec` on that very input. Request words
are parameters of the programs. Both programs must be admitted throughout
the same domain. There is no UB outcome or permission to add behaviors
on an error. This is a preorder on programs, with equality of behaviors
after quotienting by mutual refinement. It is independent of the natural
order on words, counts or execution budgets.

* Success reports the ordered return words and the entire final caller
  state, including the backing base, bytes with initialization bits, and
  chronological data events. Length leaves the caller untouched.
* A fault reports only the first diagnostic, including access details
  when applicable. It hides previous returns, events and partial memory.
  This observation says nothing about rollback. The suffix is unreachable.
* `skip` returns an empty list with the original state. Empty behavior
  would admit **no** complete result, even a fault. Inclusion alone could
  hold vacuously for a diverging program, a missing entry or an empty
  input domain. Exhaustion at a particular budget is inconclusive.
  `translated_nonempty` gives a completion on each admitted input.
  `terminates` checks both branches and every actual successful prefix,
  with a common bound for each reached invocation. All program trees
  are finite and there is no scheduler loop.
* `compile` preserves external binary choice and sequencing and selects
  fixed invocation descriptors. The only nondeterminism is the choice
  made by the caller. `line_order` proves that inclusion for two admitted
  straight lines reduces to equality of their unique outcomes.

## Scope and proof route

The [base snapshot][base] supplies the [length][length] and [codec][codec]
images and the [short-call execution theorems][short]. Code is immutable
and separate from mutable data (Harvard). The packet for a complete return
abstracts valid caller linkage. No fetch from caller RAM, stack-linkage
validation, self-modification or arbitrary instruction lifting is modeled.

1. `pcode_exact` uses `Short.exec_iff`. Length executes the raw image on
   every `UInt64` at budget 32 and observes unsigned EAX. The arithmetic
   count is 1 through 10, including 10 for bit 63. SQLite wire encodings
   use at most nine bytes. Short puts require `x.toNat < 16384`. Gets
   exclude precisely two initialized leading continuation bytes. They
   include noncanonical pairs, absent backing and uninitialized bytes.
   Invalid layouts, store bounds and read faults remain observable.
   Codec completion uses a fresh existential fuel for each checked
   invocation and excludes exhaustion. `Codec.decode_iff` admits just
   the pinned codec image. `rejected` proves that failed decoding returns
   the diagnostic before execution. A failed lift cannot produce an
   admitted image. Length uses only its literal fixture.
2. [Program induction][programs] proves `translated_iff`. Matching
   complete prefix states lets the proof apply the suffix hypothesis
   precisely where `Admitted` requires it. The reverse implication
   constructs executions. `line_admitted` and `line_iff` identify the
   existing `Short.InDomain` and `Short.Execs` interfaces. `terminates`
   uses raw length termination and the 12- and 16-IMARK checked codec
   theorems, even when the result is a fault.
3. `RefinesOn.trans`, `choice_mono` and `compile_seq_mono` compose
   refinements. The latter needs the suffix comparison only on a common
   postcondition covering successes of the larger prefix. `observed_iff`
   transports comparisons through any common final observer with an
   arbitrary external frame. A lossy projection before sequencing could
   discard bytes needed by a later get. [`translated_frame`][frame]
   additionally proves preservation of the initial event prefix, base,
   size and all backing outside the first two buffer bytes and the
   eight-byte result span on success.
4. [`mix_admitted`][mix] covers length of any word followed by a short
   put and get on **all** initial states and layouts. A successful put
   implies enough backing for its width and establishes short input.
   `mix_success` with valid layout and sufficient backing proves the
   three counts, final event and eight result bytes. `strict_mix` compares
   putting 128 to the choice of putting 128 or 129 in these mixes.
   The extra outcome at the default input has identical return counts
   but a different final stored word. Reverse inclusion fails.

## Fuel and trust boundary

[`scan`][fuel] records each attempted marker with its input configuration
and successor or terminal result, including a terminal fault. The history
is a proof instrument separate from the public observation.
[`length_scan` and `codec_scan`][steps] erase the history to the actual
interpreters, treating absent results as exhaustion. `scan_prefix` proves
prefix growth. `scan_stable`, `length_stable`, `codec_stable` and
`checked_stable` prove stability after completion. Layout rejection can
finish before any marker. None of these fuel facts by itself proves
semantic refinement.

`oracle_criterion` reduces exactness of another projected entry relation
to existence of a complete reply and inclusion in the concrete p-code
replies. Uniqueness on the p-code side gives the other direction.
`Exact.runs_iff` and `Exact.refinement_iff` then apply to compositions.
This interface leaves both obligations open for an independent ISA
model. It cannot rule out additional diverging runs of that model.
An ISA proof would also need independent Sail x86 fetch and decode of
the same immutable bytes, entry and return conventions, data and fault
projections, and justification for composing calls across hidden machine
state. Arithmetic specifications, generated programs and other lifts
cannot establish that connection.

## Replay

From the root with Bash, GNU coreutils and the [pinned Lean toolchain](../../../lean-toolchain),
run the dependency-free fixture project.

```sh
tools/ghidra-varint/monotonicity/check.sh
```

The script verifies both source manifests, builds with warnings fatal
and runs `leanchecker --fresh` on the checks and imports.
[Checks][checks] prints headline axioms and rejects transitive dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. Kernel controls
cover the second-read fault, the first store fault, excluded long inputs,
empty lift, insufficient fuel and empty oracle. The existing
`tools/ghidra-varint/short/check.sh` adds executable mutation controls.
To force a clean core build without touching local caches, use a new
directory.

```sh
d=$(mktemp -d)
git archive HEAD lean-toolchain tools/ghidra-varint Silmaril/{,Proofs/}Machine/Ghidra/Varint | tar xf - -C "$d"
(cd "$d" && tools/ghidra-varint/monotonicity/check.sh)
```

[base]: https://github.com/hiloopai/silmaril-lean/tree/4262be912ce4c6f6bc2f304336d1e064a61127b7/tools/ghidra-varint
[order]: ../../../Silmaril/Semantics/Operational/Program/Defs.lean
[length]: ../README.md
[codec]: ../codec/README.md
[short]: ../../../Silmaril/Machine/Ghidra/Varint/Short/Thms.lean
[defs]: ../../../Silmaril/Machine/Ghidra/Varint/Monotonicity/Defs.lean
[thms]: ../../../Silmaril/Machine/Ghidra/Varint/Monotonicity/Thms.lean
[checks]: ../../../Silmaril/Machine/Ghidra/Varint/Monotonicity/Checks.lean
[fuel]: ../../../Silmaril/Machine/Ghidra/Varint/Monotonicity/Fuel.lean
[programs]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/Monotonicity/Programs.lean
[frame]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/Monotonicity/Frame.lean
[mix]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/Monotonicity/Mix.lean
[steps]: ../../../Silmaril/Proofs/Machine/Ghidra/Varint/Monotonicity/Fuel.lean

## Isolated backends

[Optional replay](overlay.sh) stages the base and **one** public backend
pin in a temporary directory. The library imports none of these backends.
Run from the checkout with Git, elan, Bash, Python 3.10+ and GNU coreutils.
Missing commit objects are fetched by SHA from `origin`. The external
checks also need network access, curl, a C toolchain, pkg-config, GMP
and zlib development headers. The upstream installers cache pinned
dependencies outside the repository. No generated artifacts are checked in.

```sh
for backend in cfg-length cfg-codec sail veir; do
  tools/ghidra-varint/monotonicity/overlay.sh "$backend" || exit 1
done
```

Each adapter proves `certified : Exact …` from executions. Its `order`
theorem identifies the order for all admitted programs with the
p-code order. The header's `Exact.runs_iff` also gives both directions
at each complete observation, so the same frames and strict witness
apply. The proof script prints axioms, [audits local
declarations](Audit.lean.in) and replays the resulting module and
imports in a fresh kernel.

| Adapter | Public source | Projection and limits |
| --- | --- | --- |
| [CFGLength](CFGLength.lean) | [#10156, `fcb93b61`][cfg-l] | Checked length CFG at budget 32, EAX and opaque caller via `Backends.length_eq`. Codec remains raw. |
| [CFGCodec](CFGCodec.lean) | [#10158, `afc39bf5`][cfg-c] | `projection` uses `Backends.Codec.runChecked_eq` at every fuel, including faults. On success the full caller state and ABI count agree. Length remains raw. |
| [SailLength](SailLength.lean.in) | [#10156, `fcb93b61`][sail] | `projection` runs the generated Lean dispatcher from PC 0 with input RDI and arbitrary other seed registers. For fuel ≥ 32 the final RDI is zero and unsigned full RAX is `measured x`. The adapter passes caller state through and uses raw codec calls. |
| [VeIRLength](VeIRLength.lean) | [#10159, `3cc6b13a`][veir] | `projection` calls upstream `interpretFunction` with the encoded input registers. For arbitrary VeIR memory it returns that same memory and a non-poison i64 in slot 1 equal to `measured x`. The premise is exact inspected graph identity in a verified context. Codec state is separate and codec calls remain raw. |

**Sail length.** The script checks SHA-256
`249eb6fa905a1d72c6be1c19209888a988ffcd34ed20ef360ea5a8e3e2823b35`
of the emitted model. It uses [Sail 0.20.3][release] and [lean-sail][support].
The generated project needs legacy imports, so the dispatcher proof
and adapter are assembled there only. The kernel checks the Lean
dispatcher, with no theorem for the Sail translator, driver, native
execution or equality of all flags.

**VeIR length.** [VeIR][upstream] pins Lean v4.35.0-rc4. The script
rebuilds these sources separately under that toolchain. The pinned
checker verifies MLIR SHA-256
`a17b65e6a8ff3f7494bc1b4416cf18c8f9feea87de49a9bd7bcc96e78532edb4`,
forces fresh reification, compares the inspected context and rejects
seven verified edits. The kernel checks the closed graph equality and
execution under the stated shape premise. The file read, parser,
verifier, reifier and compiled shape comparison are external to that
proof. A digest identifies bytes and cannot prove parser correctness.

**Open extensions.** The [emitted codec checks][emitted-codec] cover
selected Sail memory operations, VeIR span checks and bounded replay,
plus executable comparisons. They do not certify the emitted codec
graphs end to end. No order theorem here replaces put/get with emitted
Sail or VeIR, equates independent runtime memories, or certifies a
general compiler. Direct helper entry and long codec inputs are outside
the request translation. None of the adapters supplies ISA semantics.

[cfg-l]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/Silmaril/Machine/Ghidra/Backends/Thms.lean
[cfg-c]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/Silmaril/Machine/Ghidra/Backends/Codec/Thms.lean
[sail]: https://github.com/hiloopai/silmaril-lean/blob/fcb93b6147203a248058bb645f11bc5ff7d69a22/tools/ghidra-varint/backends/sail/Check.lean.in
[veir]: https://github.com/hiloopai/silmaril-lean/blob/3cc6b13ad286e47de9a1a1b93042807a5a9ee5e8/tools/ghidra-varint/backends/veir/Length/Thms.lean
[release]: https://github.com/rems-project/sail/releases/tag/0.20.3-binary
[support]: https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9
[upstream]: https://github.com/opencompl/veir/tree/4888294eb0bd4acba85ba530f57408b356160f05
[emitted-codec]: https://github.com/hiloopai/silmaril-lean/tree/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec

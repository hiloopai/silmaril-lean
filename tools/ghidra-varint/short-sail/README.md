# Generated Sail execution of short SQLite varints

[Pair.lean.in](Pair.lean.in) proves the end-to-end result for every unsigned
input below 16384 on the backed layout below. The **generated Sail
dispatcher** puts the word and gets it back using exactly the packed
memory returned by put. The two raw Ghidra invocations and the
[independent Sail x86 oracle][oracle] agree on the two returned widths,
the whole caller state and the ordered data events. All eight result
bytes contain the original little-endian word. The get theorem also
covers noncanonical short encodings supplied independently of put.

The two uses of Sail have different roles. The [generated program][backend]
is an untrusted translation of p-code. The ISA reference is an
independently extracted specialization of [Sail x86][x86] fetched from
the immutable [SQLite 3.50.4 fixture][fixture]. The Lean result is
relative to **that specialization and its extraction assumptions**.
Agreement with a program emitted from p-code alone gives no ISA guarantee.

## Reproduce

From a public repository checkout with Bash, Git, tar, curl, sha256sum,
Python 3 and elan on a supported Linux host, run

```sh
tools/ghidra-varint/short-sail/check.sh
```

[check.sh](check.sh) archives only the pinned public inputs into a fresh
temporary tree, fetching missing commits from origin. It checks equality
of the fixture hex and raw lift across both pins and verifies the fixture
digests. It runs the original graph exporter and Sail emitter, checks the
Sail source hash, and regenerates `Lift.Model` with Sail's Lean backend.
The script checks that hash too. The proof templates are compiled beside
the generated legacy Lean modules. No generated sources, dependencies or
changes to the root Lake project are needed in the checkout.

| Input | Pin |
| --- | --- |
| [Oracle, raw semantics and short proofs][oracle] | `f006cef5449e872c28e5f3961374860f52446f61` |
| [Codec graph and Sail emitter][backend] | `afc39bf533f2790e3b013983824d2e43bd021895` |
| [Sail release, platform digests and bundled Z3][release] | 0.20.3 |
| [lean-sail][support] | `e4745c82fe329f162700020dcd31da6b342473b9` |
| Lean | `leanprover/lean4:nightly-2026-11-05` |
| SHA-256 of emitted `model.sail` | `09ab82a56ea8b74b775a5b1d3745c050f2e7150cc4e455f6890b6a31ff86dbee` |
| SHA-256 of generated `Lift/Model.lean` | `a0784641c60c303b0de2ff91bca06c7190bd6ac2ce5ad397dda3fedfa1f68d3e` |

Warnings fail the build. The [transitive audit][audit] checks **every local
declaration** in every proof unit against `propext`, `Classical.choice`
and `Quot.sound`. `leanchecker --fresh Checks` replays the full import
closure. [Executable controls](Checks.lean.in) check boundary pairs,
a nonempty caller prefix, an overlong get, exhaustion, missing
initialization, changed code bytes and a rejected lift.

[negative.sh](negative.sh) deliberately bypasses the positive digest check
for a second, well-typed Sail program. It changes the one-byte return to
2 and increments the event count by 2. After regenerating Lean in a
separate tree, a witness checks the wrong result and count on input 42.
Both the path proof and the memory proof must fail against this candidate.
A compiler or import error before the witness also fails the test.

## What Lean checks

All statements live in `ShortSail`. Start with [`pair_eq`](Pair.lean.in)
for the literal two calls or [`concrete_iff`](Programs.lean.in) for one
call quantified over **all** returned packed memories.

| Layer | Result |
| --- | --- |
| [Dispatcher](Dispatch.lean.in) and [paths](Paths.lean.in) | `run` uses generated `valid`, `initial`, `step`, and return truncation. The proof reduces the dispatch at all 34 reached PCs. The four paths simplify the actual branch, scalar and memory expressions. Fuel counts markers including return. |
| [Packing](Packing.lean.in), [slices](Slices.lean.in), [memory](Memory.lean.in) | `encode_inj` and `log_eq` give a lossless state representation. `read_pair` and `write_pair` discharge the path lemmas' memory premises by reducing generated `locate`, `read_byte`, `write_bytes`, `record` and the integer slice functions. |
| [Calls](Calls.lean.in) | `executes` proves termination without a correspondence premise. `stable` preserves a non-exhausted result under extra fuel. `completed_unique` excludes other completed results and all non-timeout faults. `retirement` and `raw` connect to checked and raw p-code and the oracle. |
| [Programs](Programs.lean.in) and [pair](Pair.lean.in) | `bound_to_image` ties completed calls to decoded hex and checked fetch rows. `oracle_iff` and `pcode_iff` equate behavior sets on every scoped input. `completed`, `frame`, `roundtrip` and `pair_eq` give non-vacuity, preservation and the unique pair result. |
| [Order](Order.lean.in) | `order` and `pcode_order` preserve and reflect behavior inclusion on a common domain. `choice_mono` and `sequence_mono` allow monotone substitution. `strict_pair` shows that adding the alternative 129 to the pair for 128 strictly adds behavior. |

A Sail memory contains an integer base, length, validity bitmap, packed
little-endian data, event count and newest-first event stack. Missing
cells have zero validity and zero payload. Each initialized byte occupies
eight data bits and one validity bit. The proof splits the array around
the write, replaces only that window, and proves the corresponding
integer slice updates. Event order is normalized by reversing the stack.
Equality covers every event field, the count, initial prefix, all
initialization bits and the entire array tail. The normalization relation
accepts only exact encodings. Every completed concrete result on this
domain is proved to be one.

The source, p-code and target observations include the return (EAX for
put, AL for get) and final memory. Two-byte put writes 17 before 16.
Get reads 16, then 17 if needed, then stores the word at 32. The oracle
groups eight consecutive little-endian writes into one size-8 event and
separately checks the eight RET reads and successor. Short calls never
visit PC 59. **No p-code data events are erased.** There is no assertion
of equal flag values, full register states, intermediate traces, fetch
counts, diagnostic output or timing.

## Domain, order and trust

* The shared layout has buffer 16, result 32, RSP 72, scratch [62,72),
  base zero and at least 80 cells. Bytes 72–79 encode return address 4096.
  Put accepts every value below 16384. Get accepts a first byte below
  128, or a first byte at least 128 and a second below 128. Required
  input bytes must be initialized. All other cells and prior events are
  arbitrary. The generated execution proof itself needs no linkage
  contents. Oracle composition requires the valid slot.
* The one- and two-byte put paths complete in 5 and 12 markers, and the
  get paths in 8 and 16. Uniform sufficient budgets are 12 and 16.
  Smaller budgets can exhaust. Fuel stability concerns the **same**
  call and memory. Programs use finite choice and sequence. Every
  reached call must satisfy the domain, including both alternatives.
  Sequence substitution requires every successful left prefix to reach
  the suffix's domain. A call has one completed result. Choices may
  have several. Behavior inclusion compares outputs at the **same
  input**. There is no ordering claim about different input values or
  success outside the admitted domain.
* The pinned [oracle profile and trust ledger][ledger] are part of the
  ISA boundary. Harvard fetch uses fixed code separate from mutable
  sequential RAM. Assume stable private mappings, no MMIO, paging,
  self-modification, concurrent changes or observable logging effects.
  Require the specified 64-bit application mode, flags, registers,
  selectors, segment state, canonical low addresses and clear entry
  fault state. Traps, arbitrary register seeds and hardware interrupt
  behavior are outside this profile.
* The reference relies on the fidelity of the pinned x86 model, its
  generated C, primitive evaluator, read/fetch adapter, exhaustive lane
  enumeration and reification of literal rows. Undefined flag bits must
  remain irrelevant to observable data and control. Diagnostic prints
  must neither fail nor affect execution. The oracle checks code
  windows even where an untaken branch skips fetching displacement
  bytes. Lean checks the reified paths, byte binding and observations.
  It does not derive them by interpreting the Sail x86 source in the
  kernel. The standalone command replays these proofs. Independent
  re-extraction and external C runs have [separate commands][oracle].
* On the target side the checked object is the **actual generated Lean
  program** plus the small fuel driver. Interpreting this as Sail source
  execution relies on the pinned Sail typechecker, Lean printer and
  support semantics. Python emission and the lift need no correctness
  assumption for this fixed candidate. Hash checks identify artifacts.
  The driver models the dispatch and return convention. The printing
  harness, external compiler, runtime and hardware are outside the
  kernel claim. There is no general compiler or ISA theorem, coverage
  of the helper or long values, or fault-equivalence theorem outside
  the short domain.

[oracle]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec-oracle/README.md
[ledger]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec-oracle/README.md#trust-and-reproducibility
[fixture]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/codec/codec.hex
[backend]: https://github.com/hiloopai/silmaril-lean/tree/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/codec/sail
[release]: https://github.com/hiloopai/silmaril-lean/blob/afc39bf533f2790e3b013983824d2e43bd021895/tools/ghidra-varint/backends/sail/toolchain.sh
[support]: https://github.com/rems-project/lean-sail/tree/e4745c82fe329f162700020dcd31da6b342473b9
[audit]: https://github.com/hiloopai/silmaril-lean/blob/f006cef5449e872c28e5f3961374860f52446f61/tools/ghidra-varint/monotonicity/Audit.lean.in
[x86]: https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model

# Bulk operations on shared Sail state

[Definitions](Defs.lean) · [Laws](Thms.lean) · [SC replay](SC/Thms.lean) ·
[Typed calls](SSA/Iter.lean) · [Executable examples and axiom audit](Tests.lean)

From the repository root, with the pinned Lean toolchain and Lake dependencies, run

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.Bulk.Tests
```

## Adding and removing calls

`Bulk.Mask` selects any of the eight subsets of `memset`, `memcpy` and
`memmove`. An absent operation has no command in `api m`. The empty
mask admits no extra requests. The [Sail extension](../Extension/README.md)
keeps distinct event tags for the original API and the new calls.

* Use `attach m M port` on any `Extension.Model I T E`. The port reads
  and replaces the heap on **M's own state**. The lens laws require exact
  readback, identity on unchanged heaps and coherent successive replacement.
  To stack on an `Extension.Extended`, take `(combined I A T E F).obj X`
  as the base. See [SC.locked](SC/Defs.lean) for a mutex example.
* Arrows simulate both handlers and independent environment steps.
  `Compatible.lift` constructs one from a base simulation and a cell map
  commuting with the lens and fresh-cell constructor and preserving policy.
  `spec_map` proves preservation of every outcome.
* `reduct` restricts to a submask. It respects identity and composition,
  commutes with attachment and keeps the original state and base arrow.
  `forget` drops all bulk requests. The existing `Extension.forgetStep`
  and `Extension.forgetImpl` also apply to `api m`.
* In the [institution](Institution.lean), a sentence asks whether some
  state admits a particular reply to a given issuer and call. Widening
  the sentence and restricting the model give identical truth conditions.
  This observation does not require reachability from any initial state.

## Contract and outcomes

The operations follow the byte-level conventions of
[ISO C draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf),
§§7.24.1, 7.24.2.1–2 and 7.24.6.1, with eight-bit bytes.
The caller resolves pointers to canonical `Nat` byte locations before
testing overlap. Different handles that alias must resolve to the same
locations. Object identity, lifetime, pointer validity and permissions
belong in the span predicates or in a prior pointer-resolution step.
In particular, check generation and provenance **before** erasing a handle.
A bare numeric address cannot distinguish stale handles after reuse.

`Policy.check` checks the destination, the optional source, disjointness
for `memcpy`, then the joint access gate, in that order. A valid span needs
a representable start, an unbounded end at most `limit`, and permission
for the whole range. Empty calls still check pointers and the gate. No
byte changes on a successful empty call. Null validity is a client policy.

| Reply | Interpretation |
| --- | --- |
| `some (.ok dst)` | Completed call returning the original destination |
| `some (.ub why)` | Invalid destination, invalid source, overlapping copy or diagnosed race |
| `some .error` | Unsupported access, such as a reserved atomic byte |
| `none` | No transition, e.g. the issuer lacks the required lock |

Faults and errors preserve the pre-state for diagnostics. The extra event
records issuer, call and outcome. Clients interpreting UB must stop at
the fault or implement their language's post-fault convention. A UB
diagnostic supplies no defined C continuation or rollback guarantee.

## Refinement and aliasing

`paint` reads the original heap. `walk` reads the current heap before
each write. `walk_eq` proves equality for any cell type. `loop_eq_spec`
lifts this to the entire joint state and all guarded outcomes. `inside`
and `outside` give the exact copy and frame properties.
With `Cell P`, copying preserves the bits, initialization flag and optional
provenance. Filling uses the integer modulo 256 and `Cell.fresh` marks
the byte initialized and removes its provenance. This model permits
copying uninitialized representations without interpreting them. It
does not reconstruct typed pointers from fragments.

* **Implementing memcpy with memmove.** Check the original copy contract
  first. On disjoint ranges `copy_via_move` gives exact agreement,
  including failures. `disjoint_iff` rules out every shared byte.
* **Implementing memmove with memcpy.** A single overlapping copy is UB.
  For distinct bases, each pair of corresponding singleton spans is
  disjoint. Visit offsets in descending order when the destination is
  higher, ascending otherwise. For equal bases use no copies after
  validation. `pieces_refine` proves soundness of every completed
  decomposition. `move_via_copies` proves existence when the policy
  permits the smaller accesses. `SC.region_pieces` derives that permission
  from the whole-call check for a mapped private object.

For example, shifting the first four bytes of `[1,2,3,4,5]` right by one
yields `[1,1,2,3,4]`. A forward-only loop overwrites an unread source.
The tests also cover left shifts, exact alias, touching ranges, invalid
and empty spans, address overflow, signed fills and metadata.

## Concurrency boundary

`SC.execution_iff` identifies the endpoints of an authorized call with
those of a contiguous sequence of ordinary x86-64 Sail SC loads and
stores. `SC.checked` checks mapping and prevents address wrap.
`SC.privateRegion` models a private object and takes an ordinary-byte
predicate to exclude reserved, atomic or volatile locations.
`SC.locked_replay` requires ownership of the designated Sail mutex,
retains the client's access gate and preserves the entire lock state.

The policy must justify isolation for the whole segment, including stable
lifetimes and exclusion of interfering observers. Lock protection depends
on peers obeying the same protocol. A mixed intermediate value is exhibited
in the tests. A single bulk event supplies no hardware atomicity, fence,
acquire or release. There is no claim of trace equivalence with arbitrary
interleavings or of replay on TSO or RA. The generic extension works on
those base interfaces, but a backend needs its own visibility proof.

## Typed SSA

[The intrinsic dialect](SSA/Iter.lean) uses Neel Krishnaswami's
[ssa-v2](../../../../../../NOTICES/KrishnaswamiSSA/README.md) λ_iter
syntax. Calls are impure and distinguish pointer, count and signed integer
sorts. Readback maps the application to Sail's
[LambdaSSA dialect](SSA/Defs.lean) over a sum with any compatible base.
Addresses and counts erase to 64-bit words and the fill operand to 32 bits.
`call_typed` proves typing of the erased application. `call_iff` equates
its normal evaluations with successful loop executions. Malformed
operands, blocked calls, errors and UB give no normal SSA result.
This correspondence covers the primitive application and its arguments.

## SQLite context

The public [allocation contract](https://www.sqlite.org/c3ref/free.html)
requires preservation of the common prefix on successful resize and
retention of the old allocation on positive-size failure. It forbids
access after release. The [mutex contract](https://www.sqlite.org/c3ref/mutex_alloc.html)
distinguishes dynamic and static identities, blocking entry and busy try,
and specifies null no-ops. A null or no-op mutex cannot establish isolation.

The [pinned SQLite 3.54.1 amalgamation](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
has SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
See zeroing after allocation (L32409), right shifts in formatting (L33485–33489),
a left shift (L36693) and null handling in mutex try (L30703).
The separate allocate/copy/free path at L28912 is under `SQLITE_MEMDEBUG`.
Actual locking depends on build and runtime configuration, including
`SQLITE_THREADSAFE` and the selected mutex methods. Neither API mandates
a particular copy loop. The shadow metadata, guard diagnostics and private
region are modeling choices. These proofs do not verify a SQLite build or
its compiled libc routines.

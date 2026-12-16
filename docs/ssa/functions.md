# Function contracts and calling conventions

A function contract describes what a caller can rely on. A fragment
contract describes the states and exits of an implementation. For
example, “the result is the argument plus one” says nothing about
which register holds the result or where execution resumes. An ABI
turns those details into obligations, even when the result predicate
is simply true.

[**Neel Krishnaswami**][notice] authored the SSA calculi and proofs
in *ssa-v2*, including the original revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The function interface,
ABI adapter, proofs and examples here are new Silmaril work. They
extend [typed Hoare logic][typed], [fragments][fragments] and
[transport][transport] without depending on a particular SSA calculus
or instruction set.

## Specify a fixed LP64 call

For a C runtime or allocator, start with
[`Silmaril.SSA.CallsABI.Nominal.Defs`](../../Silmaril/SSA/CallsABI/Nominal/Defs.lean).
It imports only the [scalar interface](../../Silmaril/SSA/CallsABI/Defs.lean)
and Lean's `Init`. For example, `malloc` takes a 64-bit size and returns
a pointer. Its signature doesn't guarantee that the allocation succeeds.

```lean
import Silmaril.SSA.CallsABI.Nominal.Defs

open Silmaril.SSA.CallsABI.Nominal

def malloc : Decl :=
  ⟨.foreign "malloc", .sysv64, ⟨[.i64], some (.ptr "void")⟩⟩
```

List the caller's permitted types, entry declaration and callees in
`Body`. Check each observed declaration with `check?` before erasing
its pointer tags. Two different nominal prototypes can erase to the
same register types. The [allocator example](../../Silmaril/SSA/CallsABI/Nominal/Tests.lean)
rejects a changed result tag and uses `erase_bind` to preserve the
handler's returned value, trace and state under a continuation.

| Import under `Silmaril.SSA.CallsABI` | Use |
| --- | --- |
| `Defs` or `Thms` | Scalar contracts or finite-return rules such as `inline_call` and `frames_bind` |
| `Nominal.Layout` | Record extents, member offsets and live allocation identities |
| `Nominal.Thms` | `check_erased`, `erase_bind` and `member_within` |
| `Nominal.Views.Pointers` or `Nominal.Views.Thms` | Check original metadata and current permissions with `reconstruct?`, or rewrite with `use_void` |
| `Nominal.Erase` or `Nominal.Views.Syntax` | Project Neel Krishnaswami's λ_iter terms to scalar or void-pointer types |

These modules require no SQLite or machine backend. The scalar checker
admits fixed SysV and Linux prototypes with at most six register
arguments. Clients supply the callee contract and justify binding,
defined inputs, memory access and any claim of progress.

The [SQLite call headers](../projects/databases/sqlite-ssa-calls.md)
re-export the same constants under `Silmaril.SSA.SQLite.CallsABI` and
add the pthread callback. For metaprograms that construct raw Lean
names, use `Silmaril.SSA.CallsABI` for shared declarations.

## Define a callable language

Import [`Silmaril.Logic.Hoare.Function.Thms`][functions]. In the
`Silmaril.Logic.Hoare` namespace, use the following steps.

1. Bundle the function and fragment syntax as `Typed.Program` values
   `F` and `P`. Provide `Fragment.Algebra P` for sequencing.
2. Implement [`Function.Algebra F P abi`][defs]. The key `abi` selects
   the lowering. Its `src` and `resume` map function interfaces to
   fragment entries. Each `plan f` supplies entry, body and exit
   fragments with matching intermediate indices. `realize A f` sequences
   these in order. `callThen A f next` appends a caller continuation.
3. For an abstract fragment logic `L`, give a
   `Function.CallingConvention A L`. Specify logical argument and exit
   families, admission, a fragment precondition for each argument and
   a monotone translation of each result predicate. Alternatively, for
   a `Fragment.Interpretation P`, supply a [`Function.Boundary`][boundary]
   and use its `convention`.
4. Pass `Function.logic C` or `Typed.logicFor F C` to
   `Typed.PartialCorrectness`, `TotalCorrectness`, `wlp` or `wp`.
   A precondition is a set of logical calls. The postcondition takes
   **the same call** and an exit. Include immutable caller state in
   `C.Args i` to relate outputs to values that the body overwrites.

Both judgments check admission on every input in the precondition.
Total correctness additionally demands the fragment logic's `must`
obligation. For abstract assertions, the convention author is
responsible for the meaning of admission and the return protocol.
[The rules][rules] give the following ways to use a contract.

| Goal | API |
|---|---|
| Verify the stages separately | `Plan.partial_code`, `Plan.total_code` with compatibility at both joins |
| Check one fragment judgment per caller | `partial_iff`, `total_iff` |
| Use a sound proof system for the fragment | `proofs C D` with `Typed.Sound D` |
| Compute the function's weakest preconditions | `wlp_iff`, `wp_iff` when the corresponding fragment transformer exists |
| Use a callee contract to prove a caller contract | `partial_callThen`, `total_callThen` with `Fragment.Rules.Compatible` |
| Compute behavior or propagate a final post backwards | `eval_realize`, `wlp_callThen`, `wp_callThen` with `Fragment.Compositional` |

The function logic has both transformers by `Typed.Pointwise`.
`Typed.PostMono L` supplies postcondition weakening at function level.
For compositional interpretations, fallthrough enters the next stage.
An escape bypasses all remaining stages. Compatibility checks escapes
against the final post using the original entry. The equations for
`callThen` describe raw fragment execution. A sequel that repairs
a malformed intermediate state cannot by itself certify the callee.

## Lower and lift a contract

A [representation][repr] relates a logical call to a concrete entry
and decodes a concrete exit using the call and the entry. For each
input/output index pair, `D.repr i o` gives that relation.

* `D.lowerPre p` accepts any entry encoding a call in `p`.
  `D.lowerPost p q` checks **every** such call. It requires at least
  one decoding of the exit, and all decodings must satisfy `q`.
* `D.liftPre u` requires at least one encoding and checks `u` on
  **every** encoding. `D.liftPost r` collects the
  possible logical observations of endpoint pairs in `r`.
* [`partial_lower_iff` and `total_lower_iff`][lowering] say that a
  function triple holds exactly when the lowered triple holds and
  every call in `p` has an encoding. `partial_of_fragment` and
  `total_of_fragment` lift a fragment proof if its post guarantees
  decoding coverage for the lifted inputs.
* For the exact condition on reachable exits, use `partial_lift_iff`
  or `total_lift_iff`. They check encodability, concrete safety
  with the trivial post, coverage of all observed exits, and the
  logical post on their image. The total rule also checks progress.

In `Fragment.Behavior` a trap violates safety. Nonprogress passes the
liberal test and fails the total test. Every successful exit, including
a modeled exceptional exit, is checked. `total_has_exit` gives a
witness, which may be exceptional. [Counterexamples][limits] show how
dropping the guard can reject a valid call and how taking just the
image can hide a malformed return.

The [predicate laws][laws] characterize when the maps lose no information.
Here `Representation.liftPre` is the bare universal inverse image,
without the extra admission check of `Boundary.liftPre`.

| Round trip for all predicates | Necessary and sufficient condition |
|---|---|
| `pre_roundtrip_iff` on logical inputs | Each call has at least one encoding exclusive to it. |
| `post_roundtrip_iff` on logical posts, with true guard | Each call/result pair has an exclusive entry and an exit decoding to just that result. |
| `lower_lift_pre_iff` on concrete inputs | Each entry is the unique encoding of some call. |
| `lower_lift_post_iff` on concrete posts, with fixed guard | Every exit at a guarded entry decodes for each relevant call. Each concrete pair is uniquely determined by some guarded call and result. |

[Composable transport][refinement] uses separate maps for preconditions
and postconditions. `D.refinement` can omit the guard when each entry
identifies at most one caller (`D.Separated`). `exact_refinement`
also assumes every input is encodable. `exact_onAdmitted` restricts
the input type instead. Exactness reflects translated judgments. It
does not provide an inverse on arbitrary fragment syntax or on
observations that discard machine state.

## Integer machine boundary

Import [`Silmaril.Machine.CallingConvention.Hoare.Thms`][machine].
The [adapter][machine-defs] reads the existing integer
[`Machine.CallingConvention`][cc]. Supply a `View` of registers,
addresses, PC, memory and stack links, and a `Policy` for frame size,
extra clobbers, writes and escaping exits. Use
`boundary A eval cc view policy` with a common machine state type at
all fragment interfaces. The example annotates the result as
`Function.Boundary algebra M` to retain the original interpretation
for instance search.

* `Entry` checks argument registers in list order, the entry
  snapshot, positive alignment, entry and caller alignment, space for
  the frame plus red zone, and a readable return link.
* `Return` checks the final PC against the **entry** link, the stack
  against entry SP plus link size, and the frame. Callee-saved
  registers must match even if also listed as clobbers. Outside the
  stack pointer, result registers and explicit clobbers, all registers
  must match. Memory must match outside the allowed writes and the
  half-open interval from frame floor to entry SP.
* An escape uses `Policy.escape` and its own postcondition. Use
  `Sigma Payload` for labels with different payload types. Include
  state in the payload if an exceptional exit needs an unwinding
  protocol or memory checks.
* `partial_iff`, `total_iff`, `mem_wlp` and `mem_wp` reduce the
  obligations to the stored snapshot. `refinement` is exact on the
  admitted domain because the snapshot and register reads identify
  the caller.

Given entry alignment, [`caller_aligned_iff`][checks] requires
`(entryResidue + linkSize) % stackAlign = 0`. The descriptor's
`WellFormed` test alone is insufficient. With alignment 16, residue 4
and link size 4, entry SP 20 passes but restored SP 24 fails.

The adapter checks endpoints. It does not rule out transient writes,
model word overflow, verify instruction decoding or implement stack,
floating-point or variadic argument classification. The backend must
justify its evaluator and reads. A distinct [bridge][abi] reuses
`Machine.Abi.Convention`. `ofAbi` reports malformed returns as `none`,
whereas `strictAbi` rejects them. `lowerContract_eq` and
`sat_lowerContract` identify the original contract translation and
satisfaction on the reduced model. That institution requires an
outcome per concrete input and checks all outcomes. A relation of
returns alone cannot rule out another path that makes no progress.

## Run a public client

The [machine example][example] starts at caller SP 16, passes twice
the input, pushes a link, allocates a two-cell frame and increments
the argument. The caller increments the result again. The final post
uses the state **before** argument setup. [The tests][tests] prove
that a permitted error bypasses the epilogue and sequel, while
cancellation and malformed returns fail even partial correctness.

Save this as `Client.lean` and run the commands below from the checkout.

```lean
module

import Silmaril.Machine.CallingConvention.Hoare.Examples
import Silmaril.Logic.Hoare.Transport.Thms

open Silmaril.Logic.Hoare
open Silmaril.Machine.CallingConvention.Hoare
open Silmaril.Machine.CallingConvention.Hoare.Example

example (n : Nat) : Typed.Plain.TotalCorrectness L (callers n) increment spec :=
  total_increment n

example (n : Nat) :
    Typed.TotalCorrectness M.logic ({callerState n} : Set State) fromCaller callerPost :=
  total_fromCaller n

example (n : Nat) (q : Caller → Output → Prop) :
    ¬ Typed.Plain.PartialCorrectness L (callers n) corruptLink q :=
  Example.wrong_pc n q

example (n : Nat) (q : Caller → Output → Prop) :
    ¬ Typed.Plain.PartialCorrectness L (callers n) corruptSaved q :=
  Example.changed_saved n q

open CategoryTheory
abbrev source := Transport.System.of D.onAdmitted.logic
abbrev target := Transport.System.of M.logic
def lower : source ⟶ target := refinement algebra M.eval cc view policy

example (s : Transport.Sentence source) : (s.map lower).Valid ↔ s.Valid :=
  Transport.Exact.valid_iff (exact_refinement algebra M.eval cc view policy) s

example (m : Under target) (s : Transport.Sentence source) :
    (Transport.room target).Sat m (s.map lower) ↔
      (Transport.room source).Sat ((Under.map lower).obj m) s :=
  Transport.satisfaction lower m s

#print axioms Function.Boundary.total_lift_iff
#print axioms Example.total_fromCaller
```

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Hoare.Function.Examples +Silmaril.Machine.CallingConvention.Hoare.Examples"
lake build --wfail +Silmaril.Logic.Hoare.Transport.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.Logic.Hoare.Function.Examples
lake env leanchecker --fresh Silmaril.Machine.CallingConvention.Hoare.Examples
```

[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[typed]: typed-hoare.md
[fragments]: hoare-fragment.md
[transport]: hoare-transport.md
[functions]: ../../Silmaril/Logic/Hoare/Function/Thms.lean
[defs]: ../../Silmaril/Logic/Hoare/Function/Defs.lean
[rules]: ../../Silmaril/Logic/Hoare/Function/Rules.lean
[boundary]: ../../Silmaril/Logic/Hoare/Function/Boundary.lean
[repr]: ../../Silmaril/Logic/Hoare/Function/Representation.lean
[laws]: ../../Silmaril/Logic/Hoare/Function/Contracts.lean
[lowering]: ../../Silmaril/Logic/Hoare/Function/Lowering.lean
[limits]: ../../Silmaril/Logic/Hoare/Function/Examples.lean
[refinement]: ../../Silmaril/Logic/Hoare/Function/Transport.lean
[machine]: ../../Silmaril/Machine/CallingConvention/Hoare/Thms.lean
[cc]: ../../Silmaril/Machine/CallingConvention.lean
[machine-defs]: ../../Silmaril/Machine/CallingConvention/Hoare/Defs.lean
[checks]: ../../Silmaril/Machine/CallingConvention/Hoare/Boundary.lean
[abi]: ../../Silmaril/Machine/CallingConvention/Hoare/Contracts.lean
[example]: ../../Silmaril/Machine/CallingConvention/Hoare/Example.lean
[tests]: ../../Silmaril/Machine/CallingConvention/Hoare/Examples.lean

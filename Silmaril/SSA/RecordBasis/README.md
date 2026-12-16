# Binary meet and existential hiding on minimal heaps

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs about his [123 refined rules][der].
The source questions are in `notes/lab-assertions.md` §§4.1 and
4.11, `notes/lab-assertions-theory.md` §1.9 and
`notes/lab-assertions-proof.md` §1.9.

**Unrestricted derivability of both rules remains open.** Binary meet
reduces exactly to disjoint sets of minimal heaps. On every nonempty
case left by this reduction, a generic branch selector is impossible,
even with loops and ghost instructions. A separate reduction for
existential hiding keeps only one orbit of witnesses at each minimal
input. Neither reduction changes the calculus.

## The original binary question

Both premises equate the same labels `t` and `u` at the same exits
`L`. Their entry records are `M` and `V`. Does the equation follow at
`M.meet V`? At each arrow, meet takes the **union** of the two sets of
owned heaps. Both endpoint typings at the union follow by `Der.meet`.
The missing derivation is the equation. The oracle can form the union,
and `Der.orEq` acts on **regions**. Applying the latter under a label
argument can expose a name that an earlier replacement proof had to
keep private.

The [saturation reduction][sat] changes the exits and reduces the
standard question to one entry and one unrestricted exit. Here
[`EqAt L t u P`][defs] abbreviates the actual label judgement at
`.arr A P .none`. The exit record can still carry effects. All five
`Std.specs` contracts, the empty axiom table and `HeapTypicality.effects`
are fixed. There is no restriction on the terms or the derivations,
including loops, replacement, read-only invariance, ghosts and parallel
code. Assertions are equivariant sets as in the pinned calculus.

## An exact test with two predicates and no witness

Fix the infinite name type and the data context. Names below are in
[`SSA.RecordBasis`][api].

| Result | Scope |
| --- | --- |
| `meet_core_iff` | Given the two arrow equations, the equation at `P.or Q` is derivable iff it is derivable at `core P Q`. Same clients, exits and argument. |
| `core_reduced`, `core_eq` | The two parts of the remainder satisfy `Reduced`. Repeating the reduction leaves their union unchanged. |
| `meet_failure_iff` | A failure over arbitrary records exists iff `ReducedFailure` holds in the same context. |
| `bit_failure_iff` | Equivalent test for failure of hiding a `unit + unit` witness. |

Here is how to form the [smaller test][defs]. For each environment
`γ` and argument `x`, start with the **joint** domain `P ∪ Q`.

1. Keep its minimal heaps. A heap is removed if a proper part also
   belongs to the union. The number of allocated cells decreases on
   taking a proper part, so each admitted heap extends a minimal one
   (`basis_covers`). No finiteness of the set of minima is assumed.
2. Remove all pairs `γ,x` for which every name in `x` already occurs
   in `γ`. On these pairs [input-local substitution][local] justifies
   both jumps needed by the region disjunction proof.
3. Assign each remaining footprint to the left if it belongs to
   `P`, to the right otherwise. Connect two footprints at the same
   `γ,x` if both can be framed to the same whole. Keep only connected
   components with an edge joining opposite sides.
4. Among those components, keep one only when some footprint in it
   has a common extension with a retained footprint for a *different*
   argument in the same environment. Both ends of such an ambiguity
   survive the cut.

Outside step 3 one can [observe the side][observable]. Outside step 4
one can [recover the argument][argument]. The [proof][meet] makes
finitely many cuts along entire components, which makes each cut
observable. It never collects an unbounded family of proofs indexed
by components, heaps or argument values. Framing with true and
`RecordSaturation.of_framed` restore the required domain and exits.

In [the failure equivalence][red], both entry predicates are disjoint
and their union is an antichain under extension. Every retained
component contains a conflict between the two sides and an ambiguity
of the argument. The binary witness from the earlier reduction is
eliminated. No term has to compute which side owns the heap.

## Why a general dispatcher cannot finish this proof

Suppose a label `h` takes an entry of record `B` and exits via one of
two copies of the same erased record with refinements `M` and `U`.
Connect both exits to the original stoup. To act as a generic section
of the fold, `let k = ⟨k,k⟩ in h` must agree with the identity at `B`.

[`dispatch_overlap`][dispatch] proves that for **any** equivariant
base machine, if two admitted parts `p,q` at the same argument have
a common extension `w`, then **one side must accept both parts** at
that argument. Partial semantic typing suffices. The identity has a
return outcome on `w`. Split the corresponding run before the fold,
choosing its private names away from both frames and the environment.
The fold preserves the payload and state. Apply the typing to the same
run under both decompositions of `w`. Cancellation recovers `p` and
`q`, with the same exit index.

On a nonempty reduced test this is impossible even after saturating
each side separately. A minimal heap cannot acquire the opposite
color by framing. [`no_dispatch` and `no_derived_dispatch`][no]
exclude the semantic and derivable fold identity, for either mode
and arbitrary grades. `active_of_failure` excludes an empty test.

For example, the [standard heap client][example] has an address
argument in an empty context. The left input owns one cell containing
0, the right one cell containing 1. The two cells can be at different
addresses in the same whole. A loop cannot provide the missing
selector. Yet the projection equation `fst ⟨k,k⟩ = k` **is** derivable
on this union. These results rule out the specified retraction,
leaving open proofs that depend on the particular clients or use a
different simulation square.

## Existential hiding

The premise is a single derivation for `t.wk` and `u.wk` at the
weakened stoup. Each input `(γ,x,w)` is admitted after hiding if
some witness `y` admits it. The witness occurs in the refinement.
The terms and stoup do not use it.

[`hiding_basis`][witness] restricts the original witness predicate,
preserves the premise and reflects the conclusion. The hidden domain
becomes the basis of the original hidden domain. At every admitted
input, any two remaining witnesses are related by a finite name
permutation fixing `γ`, `x` and `w` as values. Such a permutation may
exchange symmetric cells. The [construction][orbits] chooses one
orbit of complete tuples from an invariant set of orbits. It requires
neither a pure witness term nor an equivariant choice of a single
representative. This is a mathematical reduction using classical choice.

- `ex_failure_iff` gives this exact one-orbit test for **each context
  and witness sort** over all records.
- If meet holds in the context, `ambiguous_iff` discards individual
  inputs as well. Every remaining witness misses some name of the
  argument, and every admitted input has a compatible input with a
  different argument.
- `all_failure_iff` is **unconditional**. Over all contexts, existence
  of any existential failure is equivalent to a reduced meet failure
  or the latter ambiguous test for one of `Loc`, `Val`, `Tid` or
  `Lock`. The [proof][hide] uses the earlier reduction of witness
  sorts and tests meet first.

These equivalences give no decision procedure for the remaining
equation tests. They concern the original refined judgements. The
[historical powerset rules][powerset] have different structural rules.

## Reproduce

```lean
import Silmaril.SSA.RecordBasis.Example.Thms

open SSA SSA.Std Ref RecordBasis

example {N : Type} [DecidableEq N] [Infinite N] (Γ : Ctx sig) :
    RecordSaturation.MeetFailure N Γ ↔ ReducedFailure N Γ :=
  RecordBasis.meet_failure_iff

example : core (Example.cell 0) (Example.cell 1) =
    (Example.cell 0).or (Example.cell 1) :=
  core_eq (Example.cells_reduced Nat.zero_ne_one)

example (Y : sig.Ty) : RecordSaturation.ExFailure ℕ [] Y ↔ OrbitFailure ℕ [] Y :=
  RecordBasis.ex_failure_iff

#print axioms meet_core_iff
#print axioms Example.no_selector
#print axioms all_failure_iff
```

```sh
lake build --wfail +Silmaril.SSA.RecordBasis.Example.Thms
make check CHECK_TARGETS="+Silmaril.SSA.RecordBasis.Example.Thms +Silmaril.SSA.RecordBasis.Thms +Silmaril.SSA.RecordBasis.Witness.Thms"
lake env leanchecker --fresh Silmaril.SSA.RecordBasis.Example.Thms
```

[der]: ../Krishnaswami/Ref/Sound/Defs.lean
[sat]: ../RecordSaturation/README.md
[api]: Thms.lean
[defs]: Defs.lean
[meet]: ../../Proofs/SSA/RecordBasis/Meet.lean
[red]: ../../Proofs/SSA/RecordBasis/Reduction.lean
[local]: ../BasePreservation/AddressTest/Thms.lean
[observable]: ../BaseRecordEquality/Meet/Thms.lean
[argument]: ../BaseRecordEquality/Argument/Thms.lean
[dispatch]: ../../Proofs/SSA/RecordBasis/Dispatch.lean
[no]: ../../Proofs/SSA/RecordBasis/NoDispatch.lean
[example]: Example/Thms.lean
[witness]: Witness/Thms.lean
[orbits]: ../../Proofs/SSA/RecordBasis/Orbits.lean
[hide]: ../../Proofs/SSA/RecordBasis/Hiding.lean
[powerset]: ../../../docs/projects/compilers/ssa-powerset-structural.md

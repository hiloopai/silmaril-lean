# Shared memory and program equality at bed92cca

[Neel Krishnaswami][credit] wrote *ssa-v2*, its notes and its Lean
proofs. This guide compares the fixed revision
`bed92cca65c5cd18f093585f182c6932944f0ddc` with the
[earlier concurrency results](revisions-dec16.md) and the
[original 28-note checklist](../release.md). Use the
[import guide](../krishnaswami-cas.md) for source names, public
headers and build commands for `Silmaril.SSA.KrishnaswamiCAS.Thms`.
Silmaril adds the following proofs of examples from the notes.

| Question | Result and runnable example |
| --- | --- |
| Can I remove an ignored compare-and-swap (CAS)? | No in general. [A mismatch can advance the view](cas-outcomes.md). [Removing it changes the next reply](cas-discard.md), even with exactly the same final memory. |
| Do equal erased programs leave the same annotated pool? | [Two typed programs](lock-annotations.md) agree in scheduler contexts but deposit different cells under different lock formulas. |
| Can I carry an invariant through a read-only group of threads? | [A join](join-invariant.md) returns the original cell in the example, yet its safety proof must allow a different cell value. Whole-pool observations do not suffice. |

## Which separation rule applies?

The source paths here are under `notes/concurrent/`. For an **owned**
history heap, `ra/logic.md` interprets an assertion on the latest
values and requires the view to cover the last timestamps and their
publications. [Splitting this heap](revisions-dec16.md#split-a-current-history-heap)
commutes with that interpretation. At a current location an ordinary
read returns the latest value and leaves the view unchanged.

For a **shared atomic** location, `ra/cas.md` §§1–4 uses a fractional
token. Shares agree on the protocol family and the first timestamp.
The world holds the resource for the latest value. The token alone
does not make a reader current.

- **Order.** On a consecutive history a successful CAS or exchange
  reads the last message and appends its successor. A mismatch can
  read an older eligible message and joins its publication into the
  view. The order is per location. The view can propagate information
  about other locations. There is no global sequential order theorem.
- **Transfer.** For invariant `Q`, the [CAS triple](../krishnaswami-cas.md#compare-and-swap)
  requires `P ∗ Q(expected) ⊢ Q(desired) ∗ R` at every view. Success
  returns the token and `R`. Mismatch keeps the token and `P` and can
  report a fact true of every satisfiable `Q(x)`. Framing uses a
  predicate monotone in the view. Allocation needs a known family
  with a precise invariant at every value. Unsharing needs the full
  token and recovers ordinary ownership.
- **Lock.** The [checked spin loop](../krishnaswami-cas.md#a-test-and-set-lock)
  acquires by exchanging 1 until the previous value is 0. The
  destruction triple ends at unsharing. The CAS loop and subsequent
  free in the §7.1 pseudocode are separate steps to justify.

### From a triple to a run

| Source result | Scope |
| --- | --- |
| `ATriple`, §§3.5 and 5.1 | Safety of a tree with a return post and no allowed stop. Bind, iteration and frame rules compose these proofs. |
| `AGood.step`, `aSafe_not_faults`, §4 | The world survives steps with fresh binders. For a closed safe tree, fault freedom needs monotone knowledge-indexed posts, a nonempty formula type, a fitting frame and known support of the whole. Start without atomic cells, handles or lock entries. |
| `restrict_incl`, `aSafe_iff_of_noAt`, §5.3 | Restricting the machine recovers the old actions. On the **same enlarged signature**, if no subtree has an atomic root, the two safety predicates agree. A single old action also lifts. Relabelling entire old trees and carrying their assertions across signatures is a further part of TR2. |

The source leaves the view-free comparisons of §2, simulation under
larger views, a postcondition for every actual atomic pool exit and
soundness of a syntax with atomic rules outside these Lean theorems.
The model triples give no fairness or termination guarantee.
`ra/step2.md` surveys broader protocols. The four operations above
implement one part of that plan.

## Which equality survives erasure?

See the [erasure client](../krishnaswami-cas.md#from-erased-equations-to-observations)
for `equations.md` §§4.15–16 and `bridge.md` §§2–3. Erasing a
ghost or a lock annotation from a program is different from
projecting a history heap to its latest values.

| Claim | Proof and premises at this revision |
| --- | --- |
| B2–3, erased equations | Translate to λ_lab with extra thread operations. `ETm.den_toLab` identifies the interpretation with the tree. `EEqv.den_eq` requires `AxLab` (every erased axiom translates to a λ_lab equation). The empty table works. `LEqv.toE_iff` then gives conservativity on embedded λ_lab terms. The choice laws of `flip` need an observation coarser than tree equality. |
| R1 and R1′, from erasures | R1 fails for annotated pools. R1′ gives equal scheduler outcomes and fault freedom in typed contexts for valid endpoints. Use equivariance, no invention, locality, W1, valid specifications, a nonempty formula type and `AxLab`. If the context permits inner equation-to-effect transfer, also require refined axioms to agree at their type on valid endpoints. |
| R2, to erasures | `CtxEqAt.out_er` transfers contextual agreement to the erasures of the **plugged** programs. The route from an outer refined equation additionally needs soundness of enabled thread laws, determinism and unmeasured loop uniformity. Arbitrary untyped contexts are outside the statement. |

The tree interpretation is the first part of the categorical bridge.
At this pin the other monads (B1b,c) and their comparison maps
remain on paper. Likewise, X5 transports erased equations along a
signature map preserving the distinguished operations, sorts and
axiom images. The [annotated transport questions X0–4](revisions-dec16.md#transport-across-signatures)
go further.

## Typing, effects and one-way refinement

- `safety.md` §§3–4 instantiates the generic induction with the
  **non-atomic** release/acquire relation. The revised
  [`Marked.Ref.CDerOn.sound_ra_direct`](../krishnaswami-cas.md#releaseacquire-soundness)
  still needs valid specifications, effect generators
  and the laws of the enabled rules, including effect preservation,
  determinism and both loop uniformity rules. Totality and read-only
  invariance still use the sequentially consistent comparison. For
  equations the conclusion gives partial validity of both endpoints.
- `hiding.md` §2 keeps whole-unit effects as a proposal. `RoU.bind`
  needs safety of the composite and a read-only continuation at the
  relevant returns. [N5](join-invariant.md) refutes unrestricted
  invariant preservation for this reading. The current typing rules
  still use segments.
- `refinement.md` §1.3 lists one-way pool comparisons on **trees**.
  For example, left sequencing and framing require a non-stopping
  first tree. The typed equation interface still requires symmetry.
  A blocked run contributes no outcome. Alternative judgments and
  deadlock observations are proposals, as is the signature split
  in `signature-proposal.md` §1.7.

## What stays open in the base calculus?

The three `lab-assertions` notes on the calculus, theory and proofs
and `Ref/{Sound,Replace}.lean` have identical blobs at `80df7ea`
and `bed92cca`. The [base proof guide](revisions-dec16.md#base-weakening-and-record-equations)
lists sufficient premises for the following **syntactic** questions.

- **S2.** Unrestricted weakening remains open for `Std.sig` and
  `Std.specs` (read, write, allocate, free and scheduler choice),
  empty equation table, `HeapTypicality.effects` and infinitely many
  names with decidable equality. An extra action or a weaker allocation
  contract changes the question. Concurrent weakening has no base
  replacement rule to transport.
- **Theory §1.9.** Combining equations of labels by meet and hiding
  an entry witness both remain open without restrictions on the base
  derivations. The concurrent rules `eqMeet` and `eqExLab` are
  primitive. Semantic agreement and endpoint typings alone supply no
  base derivation.

## Revision check

Of the original 28 notes, 15 are unchanged and 13 edited. All 16
additions are under `concurrent/`. See the [earlier comparison](revisions-dec16.md)
for the fork plan, ghost variables, signatures, RA frames and the
other source refs. The counts here exclude the Lean aggregate.

| Revision | Notes | Lean topics | Changes since the preceding row |
| --- | ---: | ---: | --- |
| `97309f8` | 42 | 628 | Marked calculus and initial atomic machine |
| `e2daad67e2a247d5555905693012233c69055588` | 43 | 658 | Native atomic world, revised non-atomic safety proof, erased-equation bridge and `RoU.bind` |
| `bed92cca65c5cd18f093585f182c6932944f0ddc` | 44 | 669 | 15 commits adding six atomic topics and five topics split out of existing files. Updated proof status and the new refinement inventory. |

In a source checkout, these commands identify the two trees and show
the files changed since the examples at `e2daad67`.

```sh
r=bed92cca65c5cd18f093585f182c6932944f0ddc
git rev-parse "$r:lean" "$r:notes"
git diff --name-status e2daad67 "$r" -- lean notes
```

The trees are `798557a305b8138503670f087c194d870403b53a` and
`fd647ebd66c6e39c327ca4aa1f519c4ca1cf8aaf`, respectively.
For the public adaptation use the [import checks](../krishnaswami-cas.md).

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md

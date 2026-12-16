# Neel Krishnaswami’s SSA — heap typicality and normalization

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, the nominal
heap semantics and questions C1 and C2. The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md),
[port guide](ssa-krishnaswami.md) and
[AssertionCompleteness guide](../../../Silmaril/SSA/AssertionCompleteness/README.md).
The proofs, counterexample and term quotient below are **new Silmaril work**.
They leave the pinned calculus and its axioms unchanged.

## Results and entry points

Use the namespace `SSA.HeapTypicality`. The main import includes the block
theorems and the quotient. The two other imports give the counterexample
and example programs. Build all three from the repository root.

```sh
lake build --wfail +Silmaril.SSA.HeapTypicality.Thms \
  +Silmaril.SSA.HeapTypicality.Reserved.Thms \
  +Silmaril.SSA.HeapTypicality.Examples.Thms
```

| Question in *ssa-v2* | New Lean API | Result |
| --- | --- | --- |
| `notes/lab-assertions.md` §§5.1, 6.4, C1 | [`specified_iff`, `rigid`, `typical`](../../../Silmaril/SSA/HeapTypicality/Thms.lean) | For fixed points-to and finite heaps, truth in the standard model transfers to every specified implementation, including on recursive real programs. |
| Same, varying points-to | [`Reserved.not_typical`, `Reserved.sound`](../../../Silmaril/SSA/HeapTypicality/Reserved/Thms.lean) | The transfer fails in a two-model class satisfying the pinned sequential soundness hypotheses. |
| Same, C1 term model and `notes/lab-assertions-ideas.md` §6.5 | [`Terms.uniform`, `Terms.faithful`](../../../Silmaril/SSA/HeapTypicality/Terms/Thms.lean), `criterion`, `uniform_blocks` | A quotient by standard derivations has one interpretation across the fixed class. The fragment below admits complete representation and reflection of equality. |
| `notes/lab-assertions.md` §§4.10, 6.4, C2 and `notes/lab-assertions-theory.md` §8.1 | [`block_total`, `normalizable_iff`, `equation_iff`, `complete`](../../../Silmaril/SSA/HeapTypicality/Blocks/Thms.lean) | Relative completeness on bounded owned heaps for direct single-exit blocks when one side leaves at most one private name live. |
| `notes/lab-assertions-ideas.md` §6.6 | [`Examples.putBack_eq`, `Examples.alloc_iff`](../../../Silmaril/SSA/HeapTypicality/Examples/Thms.lean) | Read and write-back disappear even with unknown contents. Two retained allocations defeat the functional one-name form. |

## What stays fixed in C1

[The class](../../../Silmaril/SSA/HeapTypicality/Defs.lean) fixes any infinite
name type with decidable equality, `Std.sig`, all base types,
`Val N` (numbers and pointers), pure instructions, finite partial maps,
disjoint union, the empty heap, singleton points-to, and scheduler choice.
The common language reuses the same equivariant predicates and refined exits.
The four heap step functions may vary.

`Implementation.Specified` imposes the port’s `Ref.Spec.Valid`, including
nonempty outcomes **on specified inputs**, freshness of allocation and
the frame and support clauses. Splitting off one cell, or taking the
empty footprint for allocation, determines the entire outcome set.
Irrelevant binders disappear under nominal restriction. All choices of a
fresh address represent the same allocation outcome. `specified_iff`
identifies this class exactly with extensions of the standard machine at
its faults. `distinct_implementation` defaults a missing read to zero.
With persistence at **all safe inputs**, `rigid` also forces the faults.
Framing a missing address in two different ways forces contradictory
results for read. Write and free cannot preserve that cell in the frame.

`eqReg_transfer` needs only equality of pre- and postcondition denotations.
On safe inputs the same trees have the same finite exits and divergence
in both machines. Thus `typical` transfers both partial typings and
framed agreement. It needs neither persistence nor a termination proof.
The reconstruction uses `lean/SSA/Std/{Model,Specs,HeapAlongSteps}.lean`
and `lean/SSA/Par/{Acts,Only}.lean`. The latter supplies machine extension
and persistence independently of any concurrent judgement.

### Why fixing the pure data alone is insufficient

[Reserved](../../../Silmaril/SSA/HeapTypicality/Reserved/Defs.lean) keeps
the data, pointer injection, finite maps, separation and scheduler. It
stores logical number `n` as physical number `n+1` and stores pointers
unchanged. Read decodes, write and allocation encode, and free erases.
Points-to denotes the corresponding physical singleton. All states,
including physical zero cells, still count as possible inputs and frames.

Use the **same formula** in both interpretations.
Let `covered` mean `emp ∨ ∃ l v, (l ↦ v) ∗ ⊤`. At precondition
`x = 0 ∨ ¬covered`, compare returning `x` with returning zero, with
unrestricted exit assertions. Both sides are safe. All standard heaps
are covered, so the precondition admits exactly `x = 0`. In the second
model the physical singleton containing zero admits `x = 1`.
The empty frame already distinguishes the returns.

The new model satisfies the reinterpreted framed heap specifications,
equivariance, absence of invented names, global nonblocking of real
actions, read-only read, determinism of the four heap actions and
`Machine.LocalAct`. It inherits W1 and W2. `Reserved.sound` applies
`Ref.Der.sound` with the empty set of region axioms used by `Std.specs`.
The notes also require specific equations in I3–I5, including havoc
laws. Their validity in this representation has not been established
here. The counterexample is for the stated Lean class.

## Deriving heap equations

[`Block A d n`](../../../Silmaril/SSA/HeapTypicality/Blocks/Defs.lean)
permits pure lets, pair destructuring, sum cases, abort, the four heap
actions and jumps to the single stoup of type `arr A`. The indices bound
depth and allocations per path. All pure arguments are allowed.
`Block.real` proves inclusion in `AssertionCompleteness.heapStraight`.
The sequential `effects` uses the standard action table and the parallel
generator required by `Ref.EffAlg`. `Std.specs.ax` is empty.

* **Typing.** `LocalPost n` requires absence of faults on each bare owned
  heap and the exit assertion on unframed exits with at most `n` bound
  names chosen away from the environment. `block_total` derives total
  typing at `Fx.detNb` for any allocation bound. The proof recovers a
  safe action’s footprint, names its ghost argument, carries the
  remainder as a frame, then applies the continuation rule. The state
  after each action is unique given the extended environment.
* **Naming.** `Exact P` allows at most one heap per environment.
  `Named P` allows an existential ghost to make it exact.
  `named_iff_bounded` identifies this with a uniform finite bound on the
  number of owned cells. A finite sum of tuples of locations and values
  names each such heap. The converse uses the bounded support of each
  pinned data sort. The proof needs no equivariant ordering of names.
* **Normalization.** At an exact input, `Graph` describes the actual
  unframed exit outcomes represented as `ν{y}.(a,u)` with the required
  postcondition. Determinism and injectivity at a fixed singleton binder
  make this graph `NoChoice`. The proof derives the typings of the
  program and of `RTm.specTm P Q`, inserts an identity continuation,
  and applies `Ref.Der.replace`. The result consumes P, generates one
  name, inhales Q and returns its witness. It is a normal form using
  semantic assertions, with no claim of an executable decision procedure.
* **Sharp bound.** `OneLive n` counts the intersection of the bound names
  with the support of the exit value **and** final heap in the same runs
  as `LocalPost n`. It counts dangling pointers. `oneLive_of_le` discharges
  it for `n ≤ 1`. `normalizable_iff` proves necessity and sufficiency for
  the functional one-name form. `necessary` bounds every exiting run of
  any region agreeing with such a form. `Examples.alloc_run` exhibits all
  the retained names of a program returning unit.
* **Completeness.** In `complete`, only the left block needs a post and
  a live-name bound. Unframed outcome equality carries the graph to the
  right block, which has its own arbitrary allocation bound. A permutation
  fixing the environment aligns representatives. Both blocks normalize
  to the same statement after naming the heap. Existential elimination
  hides that ghost. The resulting equation quantifies over **all** frames.

See `lean/SSA/Ref/{Assn,Judge,RulesStep,Replace,Sound}.lean`,
`lean/SSA/Nom/Restriction.lean`, `lean/SSA/Run/{Names,Agree,Triple}.lean`
and `notes/lab-assertions-theory.md` §§2.1, 3.1–3.7, 6.2.
The rule in the notes allows a vector of fresh names. The Lean
`Der.replace` binds one. The negative example concerns this latter
functional normal form only.

## Term model and open questions

[`Terms`](../../../Silmaril/SSA/HeapTypicality/Terms/Defs.lean) takes real
terms with derivable self-equations at fixed boundaries and quotients
them by `Ref.Der`. Stoup binding, consequence and framing descend to
classes. Restriction to the sides of a disjunction jointly detects
equality. Observations of region classes retain the return, final heap
and divergence in every frame. They are independent of the representative
and of the specified implementation.

`criterion` proves that `Language.C1` at the standard oracle is
equivalent to representation of every partially correct real region and
injectivity of the interpretation at every boundary. `Terms.represented`,
`Terms.faithful` and `uniform_blocks` discharge these obligations on
the indicated fragment. One derivation at the standard oracle works as
a certificate of validity across the fixed class.

The following conjectures remain open here.

1. C1 typicality when states or points-to vary **and** all the additional
   note §5.1 equations are required.
2. Full C1, including a syntactic proof calculus with a common entailment
   oracle across arbitrary models. The quotient has no proof of all
   substitution and guarded iteration laws of the proposed categorical
   term model, nor general faithfulness for recursive terms.
3. Full C2 with unbounded owned heaps, general label terms, multiple
   exits or multiple surviving private names on both sides. The
   vector-binder replacement and the alternative real-instruction normal
   form with one final update per surviving cell are also open. Failure
   of the one-name form does not refute completeness.

Krishnaswami’s historical references include Gordon Plotkin and John
Power, *Notions of Computation Determine Monads* (2002), and Sam Staton,
*Completeness for Algebraic Theories of Local State* (2010). These new
proofs use the pinned SSA semantics and rules directly.

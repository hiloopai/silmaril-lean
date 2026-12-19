# Binary label meet inside recursive handlers

**A common group of recursive handlers can use the union of the two
entry domains, even when finite backward propagation fails.**

Neel Krishnaswami states the [general meet claim][question] in *ssa-v2*,
`notes/lab-assertions.md` §4.11, lines 1830–1855. See also
`notes/lab-assertions-theory.md` §1.9. All three notes cited here are at
[`1eabe0e321b0c303a8405ad3c13431e4d40012a0`][pin].

Fix the exits `L` and labels `x` and `y`. The goal is to turn arbitrary
finite [derivations][rules] of `eqLab L x y M` and `eqLab L x y V` into
a finite derivation of `eqLab L x y (M.meet V)` in the same calculus.
[Semantic agreement][semantic] on the union is known. **Unrestricted
derivability remains open in Silmaril.**

Krishnaswami’s §1.9 proof sketch (`notes/lab-assertions-proof.md`,
lines 255–257) predates the move of effects into label types
(`notes/lab-assertions.md`, lines 54–58). It uses `cong-jump`,
disjunction and arrow extensionality.

Take `M = arr A P φ` and `V = arr A Q ψ`. Their [meet][records] is
`arr A (P.or Q) (φ.both ψ)`. To follow the sketch, extend the context
by a fresh argument variable `a : A` and weaken the exits to `L.wk`.
The sketch needs two region equations `x(a) = y(a)` there, one
under `P` and one under `Q`. The jumps use `x.wk` and `y.wk`.

Given the required typings, disjunction combines these equations under
`P.or Q` and extensionality recovers the label equation. We do not
establish [both jump equations](../release.md#base-19-record-equations)
from arbitrary premise proofs here. Failure of this step does not
refute meet. The proofs below use additional hypotheses and add no rule.

## Try the one-cell overlap

Call the first entry at key 6. Own one cell at key 9 containing 0 or 1.
The [programs][programs] can jump back to the same entry any number
of times or transfer to either of two other entries. Those entries
disagree about where to jump next.

| Entry | Left round | Right round |
| --- | --- | --- |
| Recurrent | Repeat or go to either remaining entry | Same |
| Second | Return the key | Go to the third entry |
| Third | Go to the second entry | Return the key |

The key and heap are unchanged. `Overlap.returns` and
`Overlap.diverges` witness both possibilities from the recurrent
entry on **each** heap. The [first projection][overlap] gives exactly
the single-arrow conclusion, with an arbitrary argument and cell key.
Neither program reads the cell. This tests the methods for combining
proofs on compatible inputs. The equation can also hold on larger domains.

```lean
module
import Silmaril.SSA.FeedbackMeet.Overlap.Thms

open SSA SSA.Ref SSA.FeedbackMeet.Overlap SSA.RecordBasis.Example

example (φ ψ : Fx) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ)
      (.eqLab out (.fst (loop false)) (.fst (loop true))
        (.arr Loc ((cell 0).or (cell 1)) (φ.both ψ))) :=
  one_cell φ ψ
```

The [named client][client] checks both premises, both ways of
proving the meet, and two unrelated transitivity cuts. The [three-entry
records][programs] allow just the second entry on the zero side and
just the third on the one side, in addition to their one-cell inputs.
[Unfolding][unfold] compares the two remaining entries through the
seed. [Each premise][join] then follows separately at its own color.

At the recurrent entry, fix the argument at 6. In `{9 ↦ 0, 10 ↦ 1}`,
either singleton can be the owned part with the other as its frame.
Only the zero side admits `{9 ↦ 0}`. Only the one side admits `{10 ↦ 1}`.
An observable cover cannot assign parts of the same heap to opposite
sides. So the whole record has no such cover (`Overlap.no_cover`).
`Overlap.projected` still derives the meet.

## Construct a new cut

Use [`SSA.FeedbackMeet.Cycles`][cycles]. Neither the number of
rounds nor the shape of the premise proofs is bounded. The construction
works with arbitrary specifications and effect algebras in Krishnaswami’s
nominal model. The two derivations can use all 123 rules.

* **Ordinary loops.** Write the two records as `P.prod U` and
  `Q.prod T`. Their meet is B. For `shared`, the programs are
  `fix s (pair f g)` and `fix s (pair f t)`. Partially type s at
  K and each round component under `K.prod (B.set .none)`, with
  output `(P.meet Q).set .none` or `(U.meet T).set .none`
  respectively. Only U and T need an [observable cover][covered].
  The entries of f can call any of the other entries and vice versa.
* **Different round syntax.** `project` takes the two whole-round
  partial typings at B and a derived comparison of their **first
  projections** on `P.meet Q` with stoup `K.prod (B.set .none)`.
  `invariant` builds a whole-round typing from two separate invariant
  typings. `complete` accepts any proof comparing the remaining
  projections of the **completed loops** and needs no observable cover.
* **Separate call sites.** In [`tie b`][shape], the seed and two
  copies of the whole loop are parameters. A third copy is the local
  back edge. `across` takes the two whole-round typings at B, inclusions
  of M, V and D in B, and a typed comparison of the separated bodies
  on D with calls to M, V and D respectively. It constructs a third
  loop `inner s x y b` and both comparisons on D. `component` and
  `meet` build the body comparison from a shared component’s typing.

### Why a cycle needs no termination argument

For an ordinary loop x, the [proof][complete] uses `fixDiag` to
duplicate its recursive parameter and `fixBeta` to unfold only the
outer loop. The inner loop now has x as a parameter. It routes the
first group of recursive calls back to itself and the remaining calls
to x. Do the same for y. The completed-loop equations, projected and
combined on the observable entries, justify changing the external
parameter. The open comparison justifies changing the first component
inside `congFix`. The unused entries have empty domains. Record η
and [empty-entry equality][empty] let the proof reassemble the result.

With separate call sites, [naturality][factor] exposes both copies of
the original loop. [Transitivity][cut] goes from two x parameters to
one x and one y, then to two y parameters. Changing the second copy
uses V. Changing the first uses M. The new intermediate is typed on D.
Neither supplied proof has to type its own intermediate there.

## A different route when the simulation grades disagree

[Finite propagation][api] also applies to two solutions of a common
recursion. Its [test][reach] starts at the two input records.
It permits framing, observable covers and backward steps through a
round typed at one or two previously reached contracts. A finite proof
of this test places no limit on program execution.

`loops` uses a common seed, partial round and mediator typings,
a derived open square on the invariant and the two completed-loop
equations. `mixed` constructs those equations by `fixSim`.
For each premise the mediator must be total with identity exit grades.
Either it is deterministic, or the first round is deterministic and
the second nonblocking. Different premises may use different disjuncts.
The open square and finite propagation to the union are still required.

In [`Cells`][cells], the address entry accepts a heap containing
an unrooted 0 or 1, including extensions. Allocating one zero cell
makes the first contract available on either input. The address
entry keeps recurring. Separate bit entries expose two scheduler
results in the round and in the mediator respectively.
`sides` and `joined` derive the equations. `no_joint` excludes
**every** choice of uniform grades and second invariant for these
programs on the union. `no_cover` excludes a direct observable split.

## What still blocks unrestricted meet

1. **Finite propagation can fail after every equivalent round rewrite.**
   [`Persistent.not_reached`][limits] uses a family of conflicting pairs.
   Two compatible parts fit the same whole but neither premise accepts
   both even after framing. A common return to the loop, representable
   with no bound names, preserves both frames and leads to another pair.
   The argument and parts may change. With equivariance and soundness,
   no finite `Reach` proof can accept such a pair. `identity` covers
   every inhabited [reduced][reduced] standard test with a round agreeing
   with the feedback projection. `Overlap.no_finite` applies even to
   rounds agreeing with either example round only on the zero record.
2. **The open comparison cannot be recovered by simple inversion.**
   [`Overlap.no_opening`][overlap] compares the completed loops at
   the second entry for every inhabited predicate, including the exact
   0/1 union. The corresponding open rounds disagree on the exit tag.
   The [client][client] excludes that open equation at every stoup
   refinement using soundness.

These are obstructions to two proof methods. Both example unions
are derivable. There is no general way here to align the cuts,
stoup substitutions and recursive calls of arbitrary premise proofs.
A concrete next lemma would remove just the last hypothesis of
[`mixed`][api] with the following choices.

* Take the [typed heap table][table], an empty data context,
  `M = arr Loc (cell 0) φ` and `V = arr Loc (cell 1) ψ`.
* Keep the typed seed, the two separate `Grades` proofs and the
  open square on the union. Allow different second invariants X and Y.
* Derive `eqLab L (fix s r) (slet (fix s v) h) (M.meet V)`
  without `Reach`. In particular, handle opposite simulation
  disjuncts when r can keep jumping back on a common framed heap.

The cyclic proof cannot immediately do this. Its change of parameter
uses a common recursive interface, whereas h can change the heap
or argument before re-entry. Neither a derivation nor a counterexample
for the proposed lemma is supplied.

## Check locally

```sh
p=Silmaril.SSA.FeedbackMeet
modules="Thms Cycles.Thms Limits.Thms Overlap.Thms Cells.Thms"
targets=""
for m in $modules; do targets="$targets +$p.$m"; done
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/feedback-meet/Client.lean
for m in $modules; do
  lake env leanchecker --fresh "$p.$m" || exit 1
done
node tests/ssa/krishnaswami/check_docs.cjs
```

Neel Krishnaswami wrote the calculus, its soundness proofs and the
proposed rule. See `lean/SSA/Ref/{Assn,Sound}.lean` at
[`80df7eaef18731316a51ccf036a32b6eb662b033`][notice].
The examples use the [five standard contracts][specs] with
`HeapTypicality.effects` and an empty region equation table.
The results marked `baseSpecs` use the [fourteen typed heap schemas][table].
The recursive decompositions, meet proofs, examples and obstructions
are independent Silmaril work under [MIT][license].

[question]: ../current.md#remaining-proof-questions
[pin]: ../../../../NOTICES/KrishnaswamiSSA/README.md#the-current-model
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#original-import
[license]: ../../../../LICENSE
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[records]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Assn/Defs.lean
[semantic]: ../../../../Silmaril/SSA/RuleCorrespondence/Labels.lean
[specs]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[table]: ../../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean
[shape]: ../../../../Silmaril/SSA/FeedbackMeet/Cycles/Defs.lean
[cycles]: ../../../../Silmaril/SSA/FeedbackMeet/Cycles/Thms.lean
[factor]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Cycles/Factor.lean
[complete]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Cycles/Complete.lean
[empty]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Cycles/Empty.lean
[cut]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Cycles/Cut.lean
[programs]: ../../../../Silmaril/SSA/FeedbackMeet/Overlap/Defs.lean
[overlap]: ../../../../Silmaril/SSA/FeedbackMeet/Overlap/Thms.lean
[unfold]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Overlap/Exits.lean
[join]: ../../../../Silmaril/Proofs/SSA/FeedbackMeet/Overlap/Join.lean
[api]: ../../../../Silmaril/SSA/FeedbackMeet/Thms.lean
[reach]: ../../../../Silmaril/SSA/FeedbackMeet/Defs.lean
[cells]: ../../../../Silmaril/SSA/FeedbackMeet/Cells/Thms.lean
[limits]: ../../../../Silmaril/SSA/FeedbackMeet/Limits/Thms.lean
[covered]: ../../../../Silmaril/SSA/BaseRecordEquality/Meet/Defs.lean
[reduced]: ../../../../Silmaril/SSA/RecordBasis/Defs.lean
[client]: ../../../../tests/ssa/feedback-meet/Client.lean

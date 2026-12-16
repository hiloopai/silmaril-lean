# Equality of label records by changing the entry interface

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)
states the rules in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The following are new
Silmaril proofs in his original 123-rule `SSA.Ref.Der`.

## Which hypotheses are in the source?

In `notes/lab-assertions.md` §4.11 the meet rule takes the same label
equation at two records. The existential rule takes the equation in a
context with a witness. Both have the partial endpoint typings of §4.1.
In §3.5 the witness must be absent from the terms, stoup and effects.
Neither rule asks for a proof under an extra argument binder, a support
restriction or a test on replacement.

`notes/lab-assertions-theory.md` §§1.3 and 1.9 claim weakening and the
derived rules. The sketch in `notes/lab-assertions-proof.md` §1.9
applies each equation at a new argument. See
[BaseRuleRepair](../BaseRuleRepair/README.md#equality-at-a-meet-or-an-existential-record)
for proofs using transport and an example where the application step
fails under a different valid allocation contract.

## Meet without transporting the premises

[`meet_covered`](Meet/Thms.lean) takes the two
[`TypedEquation`](../BaseRuleRepair/Records/Defs.lean) premises. Each
contains the equation and its endpoint typings with all output effect
promises dropped. The result includes both typings at the meet. There
are no conditions on the derivations, argument sorts, operation
contracts or effect algebra. Replacement and read-only invariance may
occur anywhere.

The **additional** hypothesis [`Covered`](Meet/Defs.lean) concerns only
the two entry assertions at each arrow. At fixed environment and
argument, assign each footprint in their union to a side that admits it.
The assignment must respect renaming. Two footprints assigned to
different sides cannot both be parts of the same whole, even with
different remainders. This makes the side a functional ghost observation.

* `cover_of_precise` assigns overlap to the left. Precision of the
  union forces equal remainders in any common whole. Cancellation then
  forces equal footprints.
* `cover_of_comparable` chooses the larger set at each environment.
  The choice can change with the argument. Neither set need be precise.

The [proof](../../Proofs/SSA/BaseRecordEquality/Meet.lean) duplicates
the bare label at the union into a pair at the two smaller domains.
A decoder observes a sum of two units and calls the corresponding
projection. On the diagonal, both branches return to the same label.
The observe law, case β, region disjunction and arrow η prove that
decoding after duplication gives the identity. To type the decoder,
first give the exits effect `1`, transfer the direct jump's grade to
the case and use `thenReg` to drop the exit promises.

Only now introduce the clients. Pair congruence compares the two
duplicates. `cancel_encoding` uses stoup lets to apply the decoder
without substituting a client under an argument binder. At products,
`record_ext` reassembles the equations for the label projections in
the original context, as in `BaseRuleRepair.Records`.

This establishes a sufficient condition. If one whole contains both
a left-only and a right-only footprint, no such side assignment is
possible. The proof makes no claim about derivability in that case.

## Public import and example

A location argument names a single heap cell. The two assertions may
impose arbitrary, possibly overlapping conditions on its contents.

```lean
import Silmaril.SSA.BaseRecordEquality.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

open SSA Ref SSA.Std BaseRuleRepair BaseRecordEquality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {Sg : Specs (model N)} {E : EffAlg (model N)}

private abbrev Loc : sig.Ty := .base .loc

example {P Q : Assn (model N) (Loc :: Γ)} {φ ψ : Fx}
    {t u : RTm (model N) Γ l (.lab (.arr Loc))}
    (h : (P.or Q).Entails (ptAny (.var .z)))
    (a : TypedEquation Sg E L t u (LTyR.arr (I := model N) Loc P φ))
    (b : TypedEquation Sg E L t u (LTyR.arr (I := model N) Loc Q ψ)) :
    TypedEquation Sg E L t u (LTyR.arr (I := model N) Loc (P.or Q) (φ.both ψ)) := by
  refine meet_covered ?_ a b
  apply cover_of_precise
  intro γ w f p g q x y i j hp hq
  exact ptAnyF_determinate ((model N).val (.var .z) γ) i j (h γ hp) (h γ hq)

#print axioms meet_covered
```

Save the code as `Client.lean` and run the following from the root.

```sh
m=Silmaril.SSA.BaseRecordEquality.Thms
lake build --wfail +$m +Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $m
```

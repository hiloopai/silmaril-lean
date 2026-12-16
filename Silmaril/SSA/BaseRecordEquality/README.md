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

The independent [`RecordObstruction.split_iff`](../RecordObstruction/Thms.lean)
characterizes this cover exactly by the absence of a path between
opposite exclusive domains, with edges between footprints in a common
whole. Its `no_crossing` derivation takes an effect substitution.
`meet_covered` constructs both typings and the equation without any
effect law.

## Hiding an arbitrary witness or combining indistinguishable sides

[`ex_recoverable` and `meet_recoverable`](Argument/Thms.lean) use a
different observation. Write `R(x)` for the entry of the **conclusion**
at argument `x`. In the first theorem this is `∃y. P(y,x)`. In the
second it is `P(x) ∨ Q(x)`.

The **additional** condition [`Recoverable`](Argument/Defs.lean) is
functionality of `x. R(x)` at each environment and record leaf.
Whenever two admitted footprints are parts of the same whole, they
must give the same argument. The footprints and witnesses may differ.
An argument can carry names, and there is no bound on the number
of possible witnesses. The condition is checked after hiding the
witness or taking the union. Checking it separately at each witness
or each side would miss disagreements between them.

The theorems take [`EffectSubst E`](../BaseStructure/Defs.lean) and
one effect with the read-only predicate in the original context. These
are algebra assumptions beyond the minimal `EffAlg` record. Standard
heap effects satisfy them via `heapSubst` and `Fx.one`. Neither
client needs to be read-only. There is no restriction on operation
contracts or on the derivations of the input equations or typings.

The [proof](../../Proofs/SSA/BaseRecordEquality/Argument.lean) changes
the entry to a unit label. Its body observes `x. R(x)` and passes
the observed argument to the original stoup.

1. At a known argument, the observe law equates this body with a jump.
   With exit effect `1` it inherits the jump's grade. Existential
   typing of regions then hides the argument.
2. For a smaller domain `P(x) ⊢ R(x)`, carry `∃x. P(x)` through
   the observation by read-only invariance. Functionality identifies
   the observed argument with the one promised by this invariant.
   Thus the **same body** works for each premise.
3. Stoup-let congruence gives equations for these unit labels. Apply
   [the name-free record rules](../BaseRuleRepair/Support/Thms.lean).
   Only the unit binder is added to client derivations. Exchange the
   two existentials, or distribute existential quantification over the
   union, by entailment.
4. The decoder ignores its explicit argument and calls the unit
   label. On the bare stoup, β, the observe law and η show this
   recovers the identity. `cancel_encoding` gives the original
   equation. Both conclusion typings follow from `exLab` or `meet`.
   `set_none_meet` handles grade erasure for meet.

For example, take `P(x) = a ↦ x` and `Q(x) = (a ↦ x) ∗ (b ↦ 0)`
with distinct addresses. For each `x`, the two-cell heap contains
both a left-only and a right-only footprint. No observable cover
exists, but both footprints store the argument at `a`.
`recover_from_cell` proves recoverability even with arbitrary other
cells, provided the stored value encodes the argument injectively.

These are sufficient conditions. Neither follows from §4.1 alone.
For instance, if the argument can vary freely on the same heap,
recovery fails. The unrestricted syntactic conclusions remain open
here. No failure of derivability follows from failure of these tests.

## Public import and examples

The first example uses the location argument as the address. The other
two use a stored value as the argument and the original standard heap
contracts. Values can contain pointers.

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

private abbrev Data : sig.Ty := .base .val
private abbrev G := [Loc]
private abbrev cell (N : Type) [DecidableEq N] [Infinite N] :
    Assn (model N) (Data :: G) := pt (.var (.s .z)) (.var .z)

-- The argument is the content of the cell. The second domain adds
-- arbitrary separating resources. The first domain owns just the cell.
example {L : LTyR (model N) G l} {t u : RTm (model N) G l (.lab (.arr Data))}
    (F : Assn (model N) (Data :: G))
    (a : TypedEquation (specs N) (HeapTypicality.effects N) L t u
      (LTyR.arr (I := model N) Data (cell N) .none))
    (b : TypedEquation (specs N) (HeapTypicality.effects N) L t u
      (LTyR.arr (I := model N) Data ((cell N).star F) .none)) :
    Der (specs N) (HeapTypicality.effects N)
      (.eqLab L t u (LTyR.arr (I := model N) Data ((cell N).or ((cell N).star F)) .none)) := by
  have stored (γ : (model N).env G) (x : Val N) (p : Heap N)
      (h : p ∈ (cell N).sat (γ, x)) : p.val γ.2 = some x := by
    change p = Heap.single ((model N).val (Γ := Data :: G) (.var (.s .z)) (γ, x))
      ((model N).val (Γ := Data :: G) (.var .z) (γ, x)) at h
    rw [Model.val_var, Model.val_var] at h
    subst p
    exact single_val_self _ _
  refine .effEqLab (meet_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial
    (recover_from_cell (Δ := G) (C := Data) (fun γ => γ.2) id Function.injective_id ?_)
    a b).equation rfl rfl
  rintro γ x p (hp | ⟨v, f, hv, _, j⟩)
  · exact stored γ x p hp
  · exact Heap.join_val j (stored γ x v hv)

-- The witness may carry names and need not be unique.
example {B : sig.Ty} {T : LTyR (model N) (B :: Γ) (.arr Data)}
    {t u : RTm (model N) Γ l (.lab (.arr Data))}
    (key : (model N).env Γ → N)
    (stored : ∀ γ y x p, p ∈ T.at (γ, y) x → p.val (key γ) = some x)
    (d : TypedEquation (specs N) (HeapTypicality.effects N) L.wk t.wk u.wk T) :
    TypedEquation (specs N) (HeapTypicality.effects N) L t u T.ex := by
  refine ex_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial
    (recover_from_cell key id Function.injective_id ?_) d
  cases T
  rintro γ x p ⟨y, h⟩
  exact stored γ y x p h

#print axioms ex_recoverable
#print axioms meet_recoverable
#print axioms meet_covered
```

Save the code as `Client.lean` and run the following from the root.

```sh
m=Silmaril.SSA.BaseRecordEquality.Thms
lake build --wfail +$m +Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh $m
```

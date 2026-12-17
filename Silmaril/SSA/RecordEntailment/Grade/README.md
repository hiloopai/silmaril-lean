# Can a difference in effect grades refute a label equation?

[**Neel Krishnaswami**][notice], *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. These are new results on
`notes/lab-assertions.md` §§4.1, 4.11 and
`notes/lab-assertions-{theory,proof}.md` §1.9.

**No such test can refute binary meet at the original exits.**
Suppose the two syntactic equations hold. Choose any model of the rules
and any subdomain of the union, including the whole union. Assign
arbitrary read-only, deterministic and nonblocking promises at each
entry. If the model accepts one label's partial typing there, it must
accept the other's. The test may depend on the entire entry predicate.
It need not reduce to a comparison of outcomes on individual heaps.

The [unrestricted record equations][status] and single-address S2
remain open. In particular a model may distinguish equations even when
all such grade tests agree. A missing **total** typing cannot be
inferred from a partial typing by a change of grades.

## Which models and tests?

In [`SSA.RecordEntailment.Grade`][api], [`Closed X`][defs] means
that `X` assigns truth to judgements and respects every
[generated inference][step] of the [123-rule base table][rules].
Names are infinite with decidable equality. The [five contracts][specs],
empty region axiom table and [effects][effects] are fixed.
`proven_closed` instantiates the model by derivability.
`Closed.sound` maps every derivation into any such model.

| API | Inputs | Result |
| --- | --- | --- |
| `Closed.meet_partial` | Syntactic equations at the same exits, a partial grade test of one label on a subdomain of the union | The other label passes the same test. Apply to the symmetric premises to reverse the direction. |
| `Closed.meet_grades` | Two equations in the model, possibly at different exits. At the test exits, the receiver types with grades erased and the donor partially types with the desired grades. | Transfer every grade, preserving the receiver's mode. Each test input may extend any input of either equation by a disjoint frame. |
| `Closed.ex_grades` | Witness-dependent equation in the model, receiver typing at erased grades, and partial typings of both labels in the witness context | Same transfer on any test domain covered by the existential up to frames. Only the donor needs its grades in the witness context. |
| `ex_nameFree` | Derivable premises and tests, witness values with empty name support | The two lifted typings for hiding follow automatically. The entry argument can carry private names. |

The models in the first three rows can accept typings that do not
derive. No hypothesis says that a model respects either proposed
equation rule. For hiding, closure under the 123 rules alone is
**not known** to lift both test typings across an arbitrary witness.

## Why the transfer works

1. [Intersect][slices] the test record with each premise domain, keeping
   the test grades. For the first row the two syntactic equations
   supply [partial endpoint typings][endpoints] on both pieces.
2. To test other exits, first frame each equation with true.
   [`Closed.change_exits`][exits] extends the
   [one-round loop simulation][simulation] to model-only typings and
   equations. The mediator is the identity and the loop body makes no
   recursive calls. This lets the effect rule use each equation at the
   test exits.
3. Meet or hide the resulting **typings** by the original `meet` or
   `exLab` inference. Subtyping restores the test domain. Reflexivity
   and `eqEffectLab` let the partial typing supply the grades without
   losing an independently established total mode.

The last step produces a typing. It supplies no equation at the
combined record. For comparison, [clients with a common entry
map][sections] can satisfy both equations by a different proof.
The [S2 trial][s2] asks for an equation of shifted regions at one
fresh address. Rejection at a stronger exit alone cannot refute it.

## Public client

The [two cell domains][cells] coexist on a common heap and have no
generic side selector. The first example excludes a deterministic
nonblocking grade discrepancy there, even for unrelated premise
derivations. The second supplies concrete syntactic premises and a
donor. That simple pair also has a projection equation at the union.

Save as `Client.lean`.

```lean
module
import Silmaril.SSA.RecordEntailment.Grade.Thms
import Silmaril.SSA.RecordBasis.Example.Thms

open SSA SSA.Std Ref BasePreservation.Escape RecordEntailment.Grade
open RecordBasis.Example (Loc cell)

private noncomputable def both (φ : Fx) : LTyR (model ℕ) [] (.arr Loc) :=
  .arr Loc ((cell 0).or (cell 1)) φ

-- Any rejection of this form contradicts a rule of the original calculus.
example {l : sig.LTy} {L : LTyR (model ℕ) [] l} {t u : RTm (model ℕ) [] l (.lab (.arr Loc))}
    {X : Site.J ℕ → Prop} (h : Closed X)
    (p : RecordBasis.EqAt L t u (cell 0)) (q : RecordBasis.EqAt L t u (cell 1)) :
    ¬ (X (.lab .part L u (both .detNb)) ∧ ¬ X (.lab .part L t (both .detNb))) := by
  rintro ⟨good, bad⟩
  exact bad (h.meet_partial p q (fun _ _ _ hw => hw) good)

-- A concrete pair with both syntactic premises and a graded donor.
private abbrev t : RTm (model ℕ) [] (.arr Loc) (.lab (.arr Loc)) :=
  .fst (.pair .stoup .stoup)

example {X : Site.J ℕ → Prop} (h : Closed X) (φ : Fx) :
    X (.lab .part (both φ) t (both φ)) := by
  have eq (n : ℕ) (i : (cell n).Entails ((cell 0).or (cell 1))) :
      RecordBasis.EqAt (both φ) t .stoup (cell n) := by
    have a : Proven (.lab .part (both φ) .stoup (.arr Loc (cell n) .none)) :=
      .subLab .stoup (.arr i (Fx.le_none _))
    exact .andBeta1 (.fst (.pair a a)) a
  have p := eq 0 (fun _ _ x => .inl x)
  have q := eq 1 (fun _ _ x => .inr x)
  exact h.meet_partial p q (fun _ _ _ hw => hw) (h.sound .stoup)

#print axioms SSA.RecordEntailment.Grade.Closed.meet_grades
#print axioms SSA.RecordEntailment.Grade.Closed.meet_partial
#print axioms SSA.RecordEntailment.Grade.Closed.ex_grades
#print axioms SSA.RecordEntailment.Grade.ex_nameFree
```

```sh
m=Silmaril.SSA.RecordEntailment.Grade.Thms
e=Silmaril.SSA.RecordBasis.Example.Thms
lake build --wfail "+$m" "+$e"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m +$e"
lake env leanchecker --fresh "$m"
```

For the [transitive axiom audit][audit] import the header and filter
for both `Silmaril.SSA.RecordEntailment.Grade` and
`Silmaril.Proofs.SSA.RecordEntailment.Grade`.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[status]: ../../../../docs/ssa/ssa-v2/current.md#remaining-proof-questions
[api]: Thms.lean
[defs]: Defs.lean
[step]: ../../BaseStructure/Defs.lean
[rules]: ../../Krishnaswami/Ref/Sound/Defs.lean
[specs]: ../../Krishnaswami/Std/Specs/Defs.lean
[effects]: ../../HeapTypicality/Blocks/Defs.lean
[slices]: ../../../Proofs/SSA/RecordEntailment/Grade/Slices.lean
[endpoints]: ../../BasePreservation/Endpoints/Thms.lean
[exits]: ../../../Proofs/SSA/RecordEntailment/Grade/Exits.lean
[simulation]: ../../RecordSaturation/Thms.lean
[sections]: ../README.md
[s2]: ../../../../docs/ssa/ssa-v2/comparisons/base-isolated-cell.md
[cells]: ../../RecordBasis/Example/Thms.lean
[audit]: ../../../../docs/ssa/ssa-v2/checks.md#checking-a-silmaril-checkout

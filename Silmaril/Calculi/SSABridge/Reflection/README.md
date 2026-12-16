# Do native LetIter equations reflect λ_iter equality?

**Neel Krishnaswami** wrote *ssa-v2*, including λ_iter, its equations,
indexed Elgot Freyd semantics and completeness proof. See the
[public notice][notice] for permission, attribution and revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The notes discuss
Jad Ghalayini and Neel Krishnaswami’s
[*The Denotational Semantics of SSA*][paper].

**Yes, for the native abort-sequencing extension at the matching signature.**
This is a new Silmaril theorem. It identifies the native and intrinsic
equation classes for arbitrary open terms, including nested loops. The
ported rules, native rules and earlier counterexamples are unchanged.

## Use the result

[Thms.lean](Thms.lean) exports the comparison. For example, a proof in the
full native theory gives a derivation using just the original source rules.

```lean
import Silmaril.Calculi.SSABridge.Reflection.Thms

open Silmaril.Calculi.SSABridge Silmaril.Isotope.LetIter.LocallyNameless

example {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {a b : SSA.Tm S .imp Γ A}
    (h : AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A)) :
    SSA.Eqv a b :=
  toIter_eqv_iff.mp h
```

The [signature translation][syntax] tags pure and effectful opcodes
separately, preserving their input and output types. Free names have
type `Empty`. All inputs are in bound slots, with the newest at zero.
`context_surjective` covers every native bound context over these types.
No decidable equality on base types or instructions is required.

The native purity threshold is always `false`. The *endpoint bound*
varies independently. The quotient API uses `EffectIteration.partiality Bool`
locally, so even a loop with a pure step has upper effect.

| Source endpoints | Native endpoints | Equality |
| --- | --- | --- |
| `.imp` | All exactly typed terms, bound `true` | `toIter_eqv_iff` for `SSA.Eqv` |
| `.pure` | Exactly typed, syntactically pure terms, bound `false` | `toIter_pEqv_iff` for `SSA.PEqv`, equality after subsumption |

Intermediates in a native proof need not have the lower bound.
The historical `Equiv` lacks an equation for sequencing effectful empty
elimination. See [the separation][abort]. For that relation,
`sequenceAborts_eqv_iff` first makes every abort explicitly bind its input
on **both** sides. Neither result decides equality.

## Quotients and interpretation

The following names are in `Silmaril.Calculi.SSABridge.Reflection`.

* [`encode_surjective`, `classEquiv`](Quotients.lean) cover every typed
  native endpoint and identify the two quotients at either bound.
  `classEquiv_mk` and `classEquiv_symm_mk` compute on representatives.
  `NativeClass` is Isotope’s [categorical equation quotient][native].
  Readback on classes is noncomputable.
* For one input, `valueHomEquiv` and `computationHomEquiv` use the actual
  hom-sets of `SSA.Syn S` and `SSA.Syn.K S`. `computationHomEquiv_pure`
  intertwines the two embeddings of values.
* [`interpret`](Interpretation.lean) sends a native computation class to
  a morphism in any source indexed model. `interpret_encode` gives the
  original denotation. `interpret_termModel_injective` proves reflection
  in the single model `SSA.Syn.interp S`.
* `eval` takes just exact native typing. Its [constructor laws](Operations.lean)
  include ordered pairing, binding, case, abort and parameterized iteration.
  `eval_subst` computes by reindexing. The parent namespace’s
  `substitution_image` covers every native pure typed substitution.
* `eval_termModel_eq_iff` characterizes native equality directly.
  `termModels_agree` equates the equality tests of the indexed and native
  syntactic models for independently chosen native typing derivations.
  The parent namespace’s `toIter_valid_iff` uses the precise native
  [locally small validity class][valid]. Its models require typing coherence,
  a shared tensor, a central unit and respect for primitive purity.

## Why erased types cause no extra equations

A positional term can have several types for a local binder, a missing
summand or a loop state. During transitivity the two derivations of the
middle term may make different choices. Raw erasure therefore cannot
serve as an inverse on typing derivations.

The [coherence proof][coherence] compares the two typings over a common
input. For matching products or sums it combines the component spans.
Where types disagree it uses maps from the initial object. The two legs
of the span are pure. Each [commuting square][squares] transports
computation across a change of inputs and outputs. For loops, naturality
changes the return type, reindexing changes the parameter and pure
uniformity changes the state. At equal endpoints the span is diagonal.
Hence `interp_eq_of_code_eq` holds in every indexed model. Source
[term-model completeness][complete] then gives `eqv_of_code_eq`.

The [reflection proof][proof] lifts the native rules to intrinsic
derivations. Coherence joins independently reconstructed representatives.
Under a binder the induction allows arbitrary typed renamings. For
uniformity it recovers a pure state map and the original source square.
For the additional abort equation it uses `SSA.Eqv.abort_bind`.
[Preservation][preserve] already admits uniformity with the square in
the extended relation.

## Source correspondence and limits

* `lean/SSA/Iter/Eqv.lean`, `notes/proofs.md` §§0.2, 3, 9.3–9.5.
  The new converse identifies Isotope’s extended relation with the
  [original equations][eqv] and term-model kernel.
* `notes/ssa.md` §5 item 3 and `notes/proofs.md` §9.1.
  `toIter_eqv_iff_C` and `toIter_D_eqv_iff` compose this result with
  [Krishnaswami’s C and D theorems][translations]. This settles the
  native extended LetIter comparison with inherited λ_lab equality,
  including the extra input of a label term. It makes no assertion
  about native λSSA graphs or their independent equations.
* `notes/lambda-iter-and-eec.md` §7 item 1.
  The comparison retains the pure state-map premise. It does not
  justify unrestricted effectful uniformity, a different effect
  discipline or an inverse between arbitrary categorical models.

## Reproduce

[Checks.lean](Checks.lean) imports just the public header. It changes a
hidden summand in a loop state, compares arbitrary native loops with
different state types, sequences aborts, reads back a value and transfers
an inequation through D.

```sh
lake build --wfail +Silmaril.Calculi.SSABridge.Reflection.Checks
lake env leanchecker --fresh Silmaril.Calculi.SSABridge.Reflection.Checks
make check CHECK_TARGETS=+Silmaril.Calculi.SSABridge.Reflection.Checks
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[paper]: https://arxiv.org/abs/2411.09347v2
[syntax]: ../Defs.lean
[abort]: ../../../SSA/NativeEquations/Abort.lean
[native]: ../../../SSA/Isotope/LetIter/Categorical/Equations/Thms.lean
[valid]: ../../../SSA/Isotope/LetIter/Categorical/Syntactic/AbortSequence/Category/Model/LocallySmallValidity/Defs.lean
[coherence]: ../../../Proofs/Calculi/SSABridge/Reflection/Coherence.lean
[squares]: ../../../Proofs/Calculi/SSABridge/Reflection/Squares.lean
[proof]: ../../../Proofs/Calculi/SSABridge/Reflection/Reflection.lean
[eqv]: ../../../SSA/Krishnaswami/Iter/Eqv/Thms.lean
[complete]: ../../../SSA/Krishnaswami/Complete/Complete/Thms.lean
[translations]: ../../../SSA/Krishnaswami/Trans/Equivalence/Thms.lean
[preserve]: ../Equations/Thms.lean

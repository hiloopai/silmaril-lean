# Ground rule presentations in Isabelle/Pure

A judgment may contain an ordered context, bound variables, a typing
environment or a whole sequent. The [ground encoding](../../../Silmaril/Logic/Isabelle/Logics/Ground/Thms.lean)
allows Pure implication to connect such judgments without making object
implication classical or giving a resource context weakening and contraction.

## From native inference rules to an axiom family

Use the existing [derivation system](../../../Silmaril/Logic/Consequence/Derivation/Defs.lean)
`D : Silmaril.Consequence.DerivationSystem J`. An instance `D.Instance r ps j`
is a single rule application with ordered premises `ps` and conclusion `j`.
A calculus must specify those instances independently of Pure. Include
freshness, formation and context restrictions in the instance predicate.
The premises of a rule are whole judgments. Global assumptions in native
proof trees are reusable.

Names below are in `Silmaril.Logic.Isabelle.Logics.Ground`.

* Given an object signature `S` and typed sentences `a : J → Pure.Sentence S`,
  `rules D a` declares one instance
  `a p₁ ⟹ … ⟹ a pₙ ⟹ a j` for each legal step. A rule without premises
  declares `a j`. These declarations are stable along signature extensions.
  They occur only where the required type and constant tables are prefixes.
* A [native rule translation](../../../Silmaril/Logic/Consequence/Derivation/Thms.lean)
  respecting the sentence representation induces raw inclusion (`rules_le`,
  `axioms_le`). Apply [the existing functor](axiom-lattices.md)
  `Isabelle.family` to this arrow. Its composition law gives the composite
  restriction of models.
* `map_derives` proves the forward implication by axiom introduction and
  repeated implication elimination. For structural encodings, prove that
  every closed native theory has a Pure model realizing its judgments at
  every valuation. Then `expansive_of_realizes` and
  `derives_iff_of_expansive` give the converse.
* The supplied `axioms D code` uses `code : J ↪ ℕ`. At `signature`, four
  monomorphic constants have types `ind`, `ind → ind`, `ind → ind` and
  `ind → bool`. In the [canonical interpretation](../../../Silmaril/Logic/Isabelle/Logics/Ground/Defs.lean)
  they mean zero, doubling, doubling plus one and membership in the set
  of true judgment codes. `sentence code j` applies the last constant to
  the binary numeral for `code j`. `realizes` uses HOL term evaluation and
  injectivity to prove the exact judgment truth condition.

## Three distinct comparisons

1. `derives_iff` compares native proof trees with Pure proofs, including
   all rules of the embedded kernel. `derives_set_iff` and `entails_iff`
   handle arbitrary sets of global premises using the existing finitary
   extension of native derivability. `mem_semanticClosure` characterizes
   closed theorems at the encoding signature.
2. `native D` uses [closed native theories](../../../Silmaril/Logic/Institution/Syntactic/Thms.lean).
   The comorphism `fromNative D code` selects the encoding signature and
   reduces a Pure model to the judgments valid in it. Every native theory
   expands, and its reduct is the original theory. The two-sided
   institution isomorphism `fragmentIso D code` restricts the target to
   the image sentences and canonical model expansions. These represent
   every admitted model uniquely up to agreement on the image sentences
   (`representative_unique`). Other Pure sentences may distinguish models.
3. Suppose `sat` is an independent satisfaction relation and
   `h : D.LocallySound sat`. `concrete_iff` gives satisfaction in each
   expanded model. `concreteIso code h` compares the realized native truth
   sets with just their canonical expansions and the encoded sentences.
   This identifies native models indistinguishable by all judgments and
   retains only identity model arrows. It does not assert that all closed
   theories are realized by concrete models.

These isomorphisms have one signature on each side. The ambient functor
still has all prefix extensions of HOL signatures and all Pure sentences.
Ground instances do not implement Isabelle's higher-order matching,
schematic substitution or elaboration. Matching a specific source calculus
and establishing soundness for its intended models are separate obligations.

## Comparing calculi

The [translation API](../../../Silmaril/Logic/Isabelle/Logics/Ground/Translation/Thms.lean)
connects rule systems to the [two closure operators](axiom-lattices.md).
For systems `D` and `F` over the **same judgments and injective code**,
the following orders coincide.

| Order | Lean comparison |
| --- | --- |
| Every native tree consequence from every finite list of assumptions transfers to `F` | `D.derives ≤ F.derives` |
| Pure derivations transfer at every signature, with global premises and both local contexts unchanged | `included_iff` |
| The entire standard-model semantic closure of the first family lies in the second closure | `semanticClosure_le_iff` |

The forward proof works even with a custom quotation. `derive_clause`
simulates a tree using local hypotheses, discharges each hypothesis by
implication introduction and gives a closed proof of the corresponding
clause. These proofs replace the source rules at every larger signature.
For the converse, the canonical models distinguish missing native
consequences at the encoding signature. This result compares **orders
between presentations**. It does not identify deductive and semantic
closure on all Pure sentences.

For a raw inclusion, `isIso_iff` tests invertibility by equality of the
native consequence relations. Comparing just the closed native theorems
would leave out hypotheses. A single new theorem at a shared code
*disproves* invertibility, even with distinct judgment types
(`not_isIso_of_new_theorem`).

A native rule translation induces `nativeMap`, with inverse image on
closed theories. It respects identity and composition. When the codes
agree along the translation, `fromNative_natural` identifies both routes
to the extended Pure institution. `fromNative_deductive_natural` uses a
derivability inclusion and a compatible entailment translation instead.

The full comparison factors as `fragmentIso.hom ≫ embedFragment`.
On sentences the second map forgets the image proof. Its model reduct
replaces an ambient model by the expansion of its observed theory.
`not_iso_full` rules out **any** institution isomorphism between this
one-signature native institution and the all-signature Pure extension.

See the [object-logic catalogue](isabelle-logics.md) for applications.

## Check the construction

The [even-number example](../../../Silmaril/Logic/Isabelle/Logics/Ground/Examples.lean)
exhibits a native tree, a Pure proof, a concrete model and a judgment
excluded from the semantic closure.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.Ground.Audits
```

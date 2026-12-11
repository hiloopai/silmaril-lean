# Isabelle modal sequents

The [Isabelle2026 manual](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf),
pp. 1–2, lists T, S4 and S43 and says the modal logics are undocumented.
The rule names and premises below come from the release theories. In particular,
the unrestricted rules in S43 prove the empty object sequent. This affects which
semantic comparisons are possible.

## Entry points

Import `Silmaril.Logic.Isabelle.Logics.T.Thms`, `S4.Thms` or `S43.Thms` under
the same prefix. In the corresponding namespace, `system` is the native
proof-tree calculus, `axioms : Isabelle.Axioms` the family of its ground rule
instances and `inst := Isabelle.family.obj axioms` the unfolded institution.
`S43.Guarded` has its own three objects. None of the four families is empty.

| Calculus | Left / right star selection | boxL / diaR | Rules that change world | Frames |
| --- | --- | --- | --- | --- |
| T | □p ↦ p / ◇p ↦ p | replace by body | boxR, diaL | reflexive |
| S4 | □p ↦ □p / ◇p ↦ ◇p | also append original | boxR, diaL | reflexive, transitive |
| S43 | same as S4 | same as S4 | pi1, pi2 | no Kripke interpretation of all sequent theorems |
| S43.Guarded | same as S4 | same as S4 | pi1, pi2 with a nonempty active list | reflexive, transitive, weakly connected |

[Syntax](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Defs.lean) uses arbitrary
atoms for the comparison with modal K and natural-number atoms for quotation.
`Form.top`, `iff`, `strimp` and `streqv` expand the source definitions.
[Step](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Rules.lean) imports the
shared propositional [LK0](../../../Silmaril/Logic/Isabelle/Logics/LK0/Defs.lean)
rules, including cut, block exchange, thinning and contraction. Each list
represents a sequence function by prefixing its elements to a tail.
`fromLK0` embeds native proof trees. The fragment excludes LK0 quantification,
individual equality, descriptions and Pure reflection. It adds no rules from
`LK.thy`. It does not model higher-order unification, proof search or arbitrary
functions of type `seq' ⇒ seq'`.

## Proofs, syntax and satisfaction

1. **Native proofs and Pure.** `Modal0.code` injectively serializes the full
   syntax of a judgment. The [prefix code](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Encoding.lean)
   records constructors, atoms, list boundaries and all six π contexts.
   `Modal0.sentence` applies the judgment predicate to the binary numeral
   for that code. `Ground.signature` declares zero, two digit constructors and
   that predicate. The [quotation lemmas](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Quotation.lean)
   split a quotation into tags, formula codes and context codes while leaving
   variable subexpressions intact. Tags and atom indices use unary prefixes,
   so large atom indices are expensive. A rule instance is a curried Pure implication between typed
   judgments over extensions of this signature. There are no instances at
   incompatible signatures. `derives_iff` preserves and reflects proofs with
   any finite list of global judgments as premises. `fromNative` is the
   model-expansive comorphism of the [ground presentation](../../../Silmaril/Logic/Isabelle/Logics/Ground/Thms.lean).
   `fragmentIso` gives an isomorphism on encoded judgments and canonical models
   of rule-closed theories at this signature.
2. **Native modal syntax.** [`Modal0.toK` and `fromK`](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Translation.lean)
   use the repository's [pointed Kripke institution](../../../Silmaril/Logic/Modal/Thms.lean)
   with its actual atom renamings and bounded model morphisms. K syntax
   round-trips identically. The opposite composite expands ¬, ∧, ∨ and ◇.
   It preserves truth at each world but need not preserve the syntax tree.
3. **Concrete semantics.** [`sat_expand_seq`](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Soundness.lean)
   identifies truth of a quoted sequent in an expanded model with truth
   of the translated implication from the conjunction on the left to the
   disjunction on the right **at every world**. A premise true only at the
   designated point would be unsound for necessitation. `kripkeIso` restricts
   both institutions to realizable judgment truth sets and their canonical
   expansions, with discrete model categories. It does not identify all Pure
   models with frames or retain the bounded morphisms of K in that quotient.

## Strong completeness on object sequents

For T, S4 and guarded S4.3, [`complete`](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Completeness.lean)
states that a closed proof of an ordered sequent exists exactly when its
translation is true at the point of **every** admissible model. `embed_complete`
covers every native K formula on the natural-number alphabet. These results
use the existing `Modal.Sat` and `Modal.Model`.

For an arbitrary set of whole sequent premises, `native_iff`, `pure_iff` and
`entails_iff` give the same consequence relation for finite native proofs,
Pure proofs and unfolded semantic entailment. The common relation is
[`Entails`](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Consequence.lean).
Each premise and the conclusion hold throughout the frame at the fixed
valuation. `closure_iff` characterizes the semantic closure of each family
on quoted sequents. The proof has three steps.

1. [Separation](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Modal0/Separation.lean)
   starts with a rule-closed theory. Exchange, contraction and thinning
   turn inclusion of formula lists into weakening. Cut permits extending
   a separated pair of sets on at least one side by any formula. Zorn's
   lemma gives a total assignment refuting any sequent missing from the theory.
2. [The canonical model](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Modal0/Canonical.lean)
   takes all such assignments as worlds. An edge passes the contents of
   every true box to its successor. The derived T, 4 and linearity laws
   give the required frame conditions. Star selection and the corresponding
   world-changing rules provide witnesses for false boxes and true diamonds.
   A truth lemma handles every constructor.
3. [Model reconstruction](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Modal0/Completeness.lean)
   applies this construction to the reduct of **any** unfolded model that
   rejects the empty sequent. That rejection supplies a point.
   `actual_model` gives simultaneous agreement on every sequent.
   `improper` shows that the remaining models accept every sequent, so they
   cannot change entailment.

`observationIso` thus covers all proper unfolded models at the declaring
signature, modulo agreement on quoted sequents. It uses the same sequent
indices and discrete truth sets on both sides. No converse representation
of arbitrary auxiliary π or star judgments by a frame is needed or claimed.
`hierarchy` gives strict inclusions of sequent theorem sets from T to S4 to
guarded S4.3 to literal S43. `replace` proves the propositional effect of
iff reflection inside arbitrary formula contexts, including nested modalities,
without introducing a Pure equation between object terms.

## Frame laws and the π premise

[`onFrameT`, `onFrame4` and `onFrame3`](../../../Silmaril/Logic/Isabelle/Logics/Modal0/Thms.lean)
characterize reflexivity, transitivity and weak connectedness independently by
validity for all valuations. Weak connectedness compares successors of a common
world. No antisymmetry or global totality is required. The
[worked proofs](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Modal0/Derivations.lean)
include normality, □p → p, □p → □□p and □(□p → q) ∨ □(□q → p).
The last proof uses both branches of a two-box π inference. A three-world
frame missing the edge from 0 to 2 refutes 4 in T. A reflexive fork refutes
the last law in S4. Raw T and S4 axiom families are incomparable because T
can strip a selected box and S4 proves 4.

In S43 the four stars select persistent left boxes and right diamonds, plus
active left diamonds and right boxes. `S43pi1` and `S43pi2` move an active
formula to the front of an accumulator and require a sequent with its body
exposed. `S43pi0` ends the recursion. The
[soundness proof](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Modal0/Soundness.lean)
uses an earliest witness among the finitely many active demands in a
counterexample. From this successor every demand still has a witness, and
one already holds there. The corresponding π premise rules this out.
`S43.Guarded` requires at least one selected left diamond or right box.
This added condition suffices even when some other modal formulas are skipped.

## Literal S43 replay

Both `lstar2` and `rstar2` can skip any formula. In `pi2` the right side
must contain a box, but neither selection has to retain it. Skipping everything
allows `S43pi0` to finish without a sequent premise. The following independent
replay uses ordinary rules in the unmodified Isabelle2026 Sequents session.
Put these two files in an empty directory.

`ROOT`

```text
session Modal_Replay = Sequents +
  options [document = false, quick_and_dirty = false]
  theories Modal_Replay
```

`Modal_Replay.thy`

```isabelle
theory Modal_Replay imports "Sequents.S43"
begin

lemma dropped: "[]False |L>"
  by (rule lstar2, rule lstar0)

lemma boxed: "\<turnstile> []False"
  by (rule pi2, rule lstar0, rule rstar0, rule dropped,
      rule rstar2, rule rstar0, rule S43pi0)

lemma refuted: "[]False \<turnstile>"
  by (rule boxL, rule FalseL)

lemma empty: "\<turnstile>"
  by (rule cut, rule boxed, rule refuted)

lemma arbitrary: "\<turnstile> P"
  by (rule thinR, rule empty)

thm dropped boxed refuted empty arbitrary
thm_oracles arbitrary

end
```

```sh
isabelle version -i
isabelle build -o quick_and_dirty=false -D .
isabelle build_log -v Modal_Replay
```

On revision `096842708b28` the build succeeds. The log shows the empty sequent
and `⊢ ?P` without premises, and `thm_oracles` lists no oracles.
[`S43.collapse`, `pure_collapse` and `disagrees`](../../../Silmaril/Logic/Isabelle/Logics/S43/Thms.lean)
prove the corresponding facts about object sequents and their quotations.
`Modal0.literalModel_rejects` exhibits a Pure model of the literal family that
rejects an impossible star judgment. `S43.guarded_lt` gives strict inclusion of
the guarded family. These results say nothing about inconsistency of Pure or
the behavior of `S43_solve`, whose aside tactic commits to its rule choices.

## Verification and source bytes

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.Modal0.Audits
```

This target checks all three public headers, the positive and negative Pure
derivation tests, and the transitive Lean axiom dependencies of the comparisons.
Source SHA-256 digests from the [Isabelle2026 release](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026_linux.tar.gz)
are listed below. The Linux archive digest is
`858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d`.

| Reference | SHA-256 |
| --- | --- |
| [logics.pdf](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf) | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
| [Sequents.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/Sequents.thy) | `17bcacc5345976eca5659f35e839cdc659489c4a58c3d087cded660fcae0204f` |
| [LK0.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/LK0.thy) | `56357c56231c0f16c3119527b0fcb00feafffea2ae896b56488fcc86a57cedd9` |
| [Modal0.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/Modal0.thy) | `ad1e8d893c25b5f16b6413d5d5c8ff45678638005504a7722016483226e70cc9` |
| [T.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/T.thy) | `3b1ae97ba6fc6c65b293b53d568c0d7a9fbed0671012dada2325326d0ee7bf82` |
| [S4.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/S4.thy) | `5e03998ff6bb69659751f8b8cce5b2c419cacc95960be816ec3f3efa2873e986` |
| [S43.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/S43.thy) | `224d1778f9373474a673f19880dbcb932c5ffc2ab7cb7202f53c0454e6fe6d08` |
| [modal.ML](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Sequents/modal.ML) | `28acc3175f88b4288bb13bf01491a6da0a7d61a30a4cf0737edd638cd1472653` |

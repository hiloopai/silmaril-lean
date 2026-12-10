# Isabelle object logics and their native institutions

The reference is Paulson's [*Isabelle's Logics*](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
of 24 October 2026. The preface (pp. 1–2) names thirteen object logics.
Chapters 2, 3 and 5 describe HOL, LK and CTT. Chapter 4 describes
sequent infrastructure. FOL and ZF have a separate manual. The preface
also names CCL, LCF, HOLCF, Cube, T, S4, S43 and ILL. The arithmetic,
datatypes, Cantor proof and CTT choice proof are developments within
these logics. Pure is the common framework.

For a raw family `A : Isabelle.Axioms`, the unfolded object in `CoIns`
is `Isabelle.family.obj A`. Its room functor is `Isabelle.rooms A`.
[Semantic closure](axiom-lattices.md) determines when an inclusion becomes
invertible. Comparing a native institution additionally requires a map of
signatures, a translation of sentences, a model functor in the opposite
direction and the satisfaction law.

## HOL sequents

The [HOL comparison](../../../Silmaril/Logic/Isabelle/Logics/HOL/Thms.lean)
takes `Isabelle.HOL.Native.theory` as `Logics.HOL.axioms`. This is the
[interpreted HOL rule fragment](isabelle-hol.md#what-the-theory-presents),
including the supported description and choice principles. Its canonical
inclusion from the original four-schema presentation is invertible
(`Isabelle.HOL.Native.inclusion_isIso`).

The independent [standard HOL institution](../../../Silmaril/Logic/Institution/Metatheory/HOL.lean)
has typed sequents `H ⊢ p` as sentences. The comparison uses the identity
on signatures. It sends the whole sequent to one Pure implication chain
over Trueprop, so the local hypotheses and conclusion have the same
valuation. Currying in the chosen enumeration of the finite hypothesis
set is injective. Decoding recovers that set and the conclusion.

The reduct forgets the judgment interpretation. Every object model
expands uniquely by interpreting the judgment as Boolean truth. This
proves the satisfaction law and both inverse identities, including on
model arrows. Signature extensions commute with the maps.

In `Isabelle.Logics.HOL` the factorization is

```text
native ── fragmentIso.hom ──▶ fragment ── inclusion ──▶ inst
```

* `fragment` retains all signatures and model categories, and restricts
  sentences to the image of `Isabelle.HOL.translate`.
* `fragmentIso` is a two-sided isomorphism of institutions.
* The composite equals the original sequent comorphism followed by the
  inclusion of the extra schemas (`fromNative_eq`). It preserves and
  reflects semantic consequence for arbitrary global premises (`entails_iff`).
* A bare Pure proposition parameter lies outside the image.
  `fromNative_not_isIso` rules out an inverse for this specific
  comorphism into the full language.

No proof-calculus completeness, equivalence of the entire theorem
provers or formalization of all HOL libraries is assumed.

## Ground rule instances

The [ground rule API](isabelle-ground.md) gives a different comparison.
It encodes whole native judgments at a fixed typed signature, proves exact
derivability and compares closed native theories to canonical Pure models
on the image language. Independent concrete semantics requires its own
local soundness proof. The isomorphism for that semantics uses only
the judgment truth sets realized by those models.

## References and checks

The [Isabelle2026 source archive](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026.tar.gz)
identifies revision [`096842708b28`](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src).
Its `doc/logics.pdf` matches the linked PDF byte for byte.

| Artifact | SHA-256 |
| --- | --- |
| `logics.pdf` | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
| `Isabelle2026.tar.gz` | `87941c6111a3a1bca585e3d8c68959882f2141c2baa3d33a699fc554f8008104` |

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.HOL.Audits \
  +Silmaril.Logic.Isabelle.Logics.Ground.Audits
```

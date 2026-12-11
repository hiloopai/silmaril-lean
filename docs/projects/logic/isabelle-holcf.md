# Isabelle/HOLCF through pointed domains

The [Isabelle2026 manual][manual] (preface, p. 1) distinguishes **LCF**,
built on classical FOL, from **HOLCF**, defined in HOL. In HOLCF a term
`F :: 'a → 'a` is a continuous map. An ordinary HOL function `f :: 'a ⇒ 'a`
can be recovered from its continuous abstraction only if `cont f`.

Import [`Silmaril.Logic.Isabelle.Logics.HOLCF.Thms`][thms]. The namespace is
`Silmaril.Logic.Isabelle.Logics.HOLCF`. There are three useful objects.

| Object | Meaning |
| --- | --- |
| [`definitions`][defs] | The [native HOL rules][hol] with a pointed-domain instance, its class laws and definitions |
| `axioms : Isabelle.Axioms` | The same presentation with eight derived rules available as proof leaves |
| `inst := Isabelle.family.obj axioms` | Pure sentences and models satisfying the presentation, varying over HOL signatures |

Every pointed ω-cpo supplies a model. Conversely **every admitted model**
at the instance signature represents a pointed ω-cpo, the entire space of
its continuous endomaps and the native least fixed point. This result uses
full HOL function spaces, including all Boolean predicates.

## Quote a recursive expression

For notation, import [`Silmaril.Logic.Isabelle.Logics.HOLCF.Quotation`][quotation]
and open the [Isabelle quotation grammar](isabelle-quotations.md) and the
HOLCF scope. `HOLCF.Thms` works without the parser. `HOLCF.Examples`
also imports the notation. `F · x` expands to `Rep_cfun F x`, `Λ x. t` abstracts the
ordinary function with `Abs_cfun`, and `μ x. t` applies `fix` to that
abstraction. These binders have domain `D`. The β rule requires continuity
of the body function. The other abbreviations are `⊥`, `⊑`, `chainᵢ(Y)`,
`cfunChainᵢ(F)` and `cfunLubᵢ(F)`.

```lean
module
import Silmaril.Logic.Isabelle.Logics.HOLCF.Examples

open Silmaril.Logic.Isabelle Silmaril.Logic.Isabelle.Logics.HOLCF
open scoped Silmaril.Logic.Isabelle.HOL.Quotation Silmaril.Logic.Isabelle.Logics.HOLCF

def recursiveId : Pure.Sentence signature := isa_deep%[signature | (μ x. x) ≡ ⊥]

example (M : ((rooms.{0} axioms).obj signature).Mod) :
    ((rooms.{0} axioms).obj signature).Sat M recursiveId :=
  Examples.fixId_valid M
```

## Read the declaration block

The [signature][sig] has nullary type operators `D` (0) and `C` (1).
`D` instantiates `pcpo`. `C` represents `D → D` in HOLCF notation.
Unadorned arrows in the table denote full HOL function spaces.
`I` is HOL's individual carrier. The symbols are positional.

| Slot | Symbol | Type | Isabelle2026 origin |
| --- | --- | --- | --- |
| 0–1 | `zero`, `suc` | `I`, `I → I` | Natural indices for [`chain`][cpo] and [`iterate`][fixrec] |
| 2–4 | `below`, `bottom`, `lub` | `D → D → bool`, `D`, `(I → D) → D` | [`po`, `cpo`, `pcpo`][cpo] |
| 5–6 | `cont`, `adm` | `(D → D) → bool`, `(D → bool) → bool` | [`cont_def`, `adm_def`][cpo] |
| 7–8 | `rep`, `abs` | `C → D → D`, `(D → D) → C` | [`cpodef cfun`, `Rep_cfun`, `Abs_cfun`][cfun] |
| 9–10 | `iterate`, `fix` | `C → D → I → D`, `C → D` | [`iterate_0`, `iterate_Suc`, `fix_def2`][fixrec] |

`signature_valid` checks all schemes. Prefix extensions preserve the
declarations. Elsewhere `axioms_eq_of_missing` identifies the axiom set
with `HOL.Native.theory`. This is a monomorphic instance. It does not impose
a domain structure on every HOL type. The [umbrella theory][umbrella]
imports `Main`, `Domain` and `Powerdomains` and sets the default sort
`domain`. Recursion on continuous endomaps here needs only `pcpo`.

## From the definitions to the native structures

The [laws][domain] have [typed structural quotations][rules].
`Law.sentence` and `Rule.sentence` contain applications, abstractions,
binders, Trueprop and Pure implication and equality. Equality between
object terms uses reflected equality. Equivalence of propositions uses
Pure propositional equality. The `Syntax` quotations can be combined with
`HOL.Shallow.Quote` and `HOLLight.Shallow.Quote`. `law_valid` and
`rule_valid` identify each sentence with its specified meaning.
The [notation tests][tests] check that every law and rule, along with
`fixBottom` and `contFixInd`, has the same certificate as its `isa%`
expression, by definitional equality.

The [representation proof][proof] proceeds as follows.

1. Successor is injective, misses zero and satisfies induction for all
   Boolean predicates. Induction on the predicate of being reachable
   gives a bijection `ℕ ≃ I` respecting zero and successor.
2. `chain Y` compares consecutive entries. `ascending_iff` identifies
   it with monotonicity. The bounds of the indicated lub are exactly the
   upper bounds of the range. On a partial order this characterizes
   `IsLUB`. The least element and these unique lubs give `OrderBot`
   and `OmegaCompletePartialOrder`.
3. HOLCF's `cont f` says that `f (⨆ Y)` is the lub of the image of each
   chain `Y`. `cont_iff` identifies this with `ωScottContinuous`, which
   entails monotonicity. `cfunIso` identifies the function subset, with
   pointwise order, with `A →𝒄 B` even for different unpointed cpos.
   `Representation.typedefEquiv` also identifies `C` with HOL Light's
   inhabited predicate carrier. Representation agrees everywhere and
   abstraction agrees on the continuous subset.
4. The iteration equations identify every finite iterate. Their lub from
   bottom gives [`Domain.fixHom`][kleene]. Its fixed-point equation and
   leastness below every pre-fixed point follow from the native Kleene
   theorem. The rules also express the bound on each iterate, monotonicity
   in the argument, guarded β, joint continuity of application and
   preservation of function-chain lubs by `fix`.
5. HOLCF's `adm P` means [`Domain.ChainClosed`][scott]. Silmaril's
   `Domain.Admissible` additionally requires membership of bottom.
   `fix_ind` therefore has three premises, chain closure, the base case
   and preservation by the function.

`representation_iff` proves both directions. [`domainModel`][expansion]
constructs the canonical interpretation on any pointed ω-cpo.
`domainInterpretation` extends it to any signature with the declaration
prefix. `lub` abbreviates the lub of a sequence's range and `iterate` takes
its index last. The equations specify `lub` only on chains and constrain
`abs` only on continuous functions. The canonical model uses bottom as
the fallback in both cases.

## What is isomorphic?

- [`definitions_iff`, `models_iff`][models] characterize both sets of
  models by Boolean truth and the native representation. `rules_isIso`
  proves that adding the derived rules induces an isomorphism **on the
  full unfolded institutions**. It is a semantic result.
- `native` uses the existing HOL sequents and `HOLLight.Entails` in
  full-function models interpreting the instance. `fromNative` curries
  each sequent into Pure. `modelEquiv` gives inverse expansion and
  projection. `entails_iff` preserves and reflects semantic consequence
  for arbitrary sets of sequents.
- [`fragmentIso`][thms] identifies `native` with the unfolded institution
  restricted to the **image of the sequent translation**. All models
  remain. `factorization` recovers `fromNative` by including this image.
  `fromNative_not_isIso` uses a bare Pure parameter outside the image
  to rule out invertibility of this comorphism on the full syntax.
  `native_square` proves that the [shared HOL translation][hol_translation]
  commutes with imposing the domain interpretation.
- `nativeHOL_le` and `hol_le` give inclusions from the two HOL presentations.
  `derivable_sound` transfers HOL Light kernel derivability to semantic
  consequence. No converse kernel completeness or equivalence of proof
  calculi is claimed. At the declared signature, native HOL alone permits
  arbitrary meanings of the new symbols. `Examples.not_isIso_fromNativeHOL`
  distinguishes this inclusion from the preceding isomorphisms.

The development covers the foundations above. It does not implement
Isabelle's class inference, theory parser, proof-term replay, general
domain equations, powerdomains or the ML `fixrec` package.

## Worked proofs and rejected variants

The [proof trees][derivation] have no global premises. `betaProof` uses
only the definition theory. `fixBottomProof` derives
`fix·F = ⊥ ↔ F·⊥ = ⊥` by unfolding in one direction and using leastness,
minimality and antisymmetry in the other. `contFixIndProof` specializes
`fix_ind` to `Abs_cfun f` and substitutes `Rep_cfun (Abs_cfun f) = f`
under the induction-step binder using the continuity premise.

The [countermodels][examples] use the vertical naturals `ℕ ∪ {∞}`.
Successor has fixed point ∞. Finiteness holds at zero and is preserved
by successor, so omitting `adm` would prove a false conclusion.
The map sending finite points to zero and ∞ to ∞ is monotone but fails
to preserve the limit. Replacing `cont` with monotonicity in β also
produces a false sentence. Soundness proves both modified rules
underivable. A third interpretation maps every fixed point to zero
and violates unfolding at successor.

## Check locally

```sh
make check CHECK_TARGETS=+Silmaril.Logic.Isabelle.Logics.HOLCF.Audits
lake env leanchecker --fresh Silmaril.Logic.Isabelle.Logics.HOLCF.Audits
```

The audit checks transitive dependencies against the repository's three
permitted Lean axioms. To compare the worked statements independently,
save this theory as `HOLCF_Check.thy` in a scratch directory and put
`session HOLCF_Check = HOLCF + theories HOLCF_Check` in its `ROOT`.

```isabelle
theory HOLCF_Check
  imports HOLCF.HOLCF
begin

lemma "cont f \<Longrightarrow> Rep_cfun (Abs_cfun f) x = f x"
  by (simp add: Abs_cfun_inverse cfun_def)

lemma "fix\<cdot>F = \<bottom> \<longleftrightarrow> F\<cdot>\<bottom> = \<bottom>"
  by (metis fix_eq fix_least minimal below_antisym)

lemma "cont f \<Longrightarrow> adm P \<Longrightarrow> P \<bottom> \<Longrightarrow>
  (\<And>x. P x \<Longrightarrow> P (f x)) \<Longrightarrow> P (fix\<cdot>(Abs_cfun f))"
  by (simp add: fix_ind)

lemma "chain F \<Longrightarrow> fix\<cdot>(\<Squnion>i. F i) = (\<Squnion>i. fix\<cdot>(F i))"
  by (rule contlub_cfun_arg)

lemma "chain F \<Longrightarrow> chain Y \<Longrightarrow>
  (\<Squnion>i. F i\<cdot>(Y i)) = (\<Squnion>i. F i)\<cdot>(\<Squnion>i. Y i)"
  by (rule lub_APP)

end
```

Run `isabelle build -D . -o quick_and_dirty=false -o skip_proofs=false`
with Isabelle2026. This checks the corresponding Isabelle statements
independently of Lean.

## Sources

The four theory files at Mercurial revision `096842708b28` match the
[release source archive][archive] byte for byte. SHA-256 digests follow.

| Artifact | SHA-256 |
| --- | --- |
| [Isabelle2026.tar.gz][archive] | `87941c6111a3a1bca585e3d8c68959882f2141c2baa3d33a699fc554f8008104` |
| [logics.pdf][manual] | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
| [Cpo.thy][cpo] | `dc29a2e3b92ffe1ba71436738ef711ad9ed699ab6e12326fc76152af273d6144` |
| [Cfun.thy][cfun] | `192cfb50faf9524f70a758398f2f7e86b6915d15cbd0dc25397b6a9ea8f3fcb6` |
| [Fixrec.thy][fixrec] | `0391cf3d02936048e582329a55bd3a6d7bb619279dcffc9317172099884c7969` |
| [HOLCF.thy][umbrella] | `c03927aefdca93c2ca2220a9cf266bba68540835033ed8ef7199088724eb75a5` |

[manual]: https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf
[archive]: https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026.tar.gz
[cpo]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOLCF/Cpo.thy
[cfun]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOLCF/Cfun.thy
[fixrec]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOLCF/Fixrec.thy
[umbrella]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOLCF/HOLCF.thy
[hol]: isabelle-hol.md
[defs]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Defs.lean
[domain]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Domain.lean
[sig]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Signature.lean
[rules]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Rules.lean
[quotation]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Quotation.lean
[tests]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Tests.lean
[expansion]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Expansion.lean
[models]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Models.lean
[thms]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Thms.lean
[derivation]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Derivation.lean
[examples]: ../../../Silmaril/Logic/Isabelle/Logics/HOLCF/Examples.lean
[proof]: ../../../Silmaril/Proofs/Logic/Isabelle/Logics/HOLCF/Domain.lean
[kleene]: ../../../Silmaril/Semantics/Domain/Kleene.lean
[scott]: ../../../Silmaril/Semantics/Domain/ScottInduction.lean
[hol_translation]: ../../../Silmaril/Logic/Isabelle/Logics/HOL/Thms.lean

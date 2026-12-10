# Isabelle2026 CTT and the λ-cube

The [CTT](../../../Silmaril/Logic/Isabelle/Logics/CTT/Thms.lean) and
[Cube](../../../Silmaril/Logic/Isabelle/Logics/Cube/Thms.lean) headers export
`axioms : Isabelle.Axioms` and `inst := Isabelle.family.obj axioms`.
Both default to the released theory outside any locale. Two examples explain
why neither default can simply be identified with the native typing calculus.

* CTT's untyped `Reduce` transfers equality between unannotated functions
  from one domain to another. The release derives `0 : F`.
* Cube's `beta` is a Pure equality. It permits expanding the subject of a
  typing with a non-typable argument. Native PTS conversion only changes a
  type and checks the target.

Both examples have [Isabelle2026 replays](../../../tests/isabelle/type-theories/)
and Lean proofs. They concern the object theories. Neither is a contradiction
in Pure or Lean.

## What the institution represents

Names below are relative to `Silmaril.Logic.Isabelle.Logics`. Each logic has
a native `system` with named inference steps, a `presentation` in the axiom
category and an unfolded `institution` for each profile. Premises of a rule
are **whole judgments**. The ordered telescope inside a judgment is separate
from the list of reusable global judgment hypotheses `H`.

[Structural quotation](../../../Silmaril/Logic/Isabelle/Logics/TypeTheorySyntax/Thms.lean)
encodes constructors, arguments, indices and context entries as a tree.
`Cube.quote` and `CTT.Judgment.quote` are injective. Packing is injective
even in the presence of an arbitrary suffix. The two languages use disjoint
outer tags. For example, inspect an open judgment without expanding a binary
numeral in the kernel.

```lean
import Silmaril.Logic.Isabelle.Logics.CTT.Examples
open Silmaril.Logic.Isabelle.Logics
#eval (CTT.Examples.paired false).quote
#check CTT.sentence (CTT.Examples.paired false)
```

The [ground-rule interface](isabelle-ground.md) turns a step into a curried
Pure implication of typed judgment applications. `derives_iff` compares
native proof trees with Pure proofs at `Ground.signature`, including arbitrary
finite `H`. `fragmentIso` is an institution isomorphism on the image sentences
and canonical expansions of rule-closed theories. The unrestricted Pure
institution has additional signatures, sentences and models.

These are ground instances over constructor syntax with explicit variable
telescopes. Tables of higher-order schematic variables, arbitrary Pure
hypothetical premises, context entries with arbitrary subjects, the Isabelle
parser and tactics are outside this translation. The comparisons below use
independent native calculi and concrete interpretations where specified.

## CTT

[Syntax](../../../Silmaril/Logic/Isabelle/Logics/CTT/Syntax.lean) separates
individuals from types. There is no universe constructor. Each declaration is
relative to its older tail. Index zero is the newest variable. In `recN` and
`split` the second bound argument has index zero. Substitution lifts through
one or two binders. The [62 primitive judgment rules](../../../Silmaril/Logic/Isabelle/Logics/CTT/Rules.lean)
preserve the source premises, including the asymmetric congruence rules and
the distinction between membership, typed equality and reduction. The two
Pure definitions `fst_def` and `snd_def` expand to `split`. Variable use and
weakening implement natural-deduction assumptions.

| `presentation w red` | Lambdas | Use of `Reduce` |
|---|---|---|
| `false true` | Unannotated | All release rules, the default |
| `false false` | Unannotated | Omits `trans_red` |
| `true red` | Explicit domain | Comparison calculus, either setting |

### Why domain erasure matters

The [source proof](../../../Silmaril/Proofs/Logic/Isabelle/Logics/CTT/Source.lean)
uses ordinary CTT rules, with no global hypotheses.

1. Under `x : F`, empty elimination inhabits `Eq(N,0,succ(0))`. Equality
   reflection gives `0 = succ(0) : N`.
2. `ProdIL` equates the two constant functions on domain `F`. Neither lambda
   records its domain. `red_if_equal` drops the type of their equality.
3. The constant-zero function is reflexively equal to itself at `N → N`.
   `trans_red` extends that equality to the constant-successor function.
4. Application congruence at zero and two β computations give `zero_one`.
   `zero_ne_succ` gives `empty_inhabited`. By empty elimination and reflection,
   `collapse` equates any two members of a formed type.

Type equality still preserves the constructor tree after forgetting identity
endpoints. `shapeModel_iff` gives a Pure model with this observation and
`nat_ne_empty` refutes `N = F`. The model accepts all membership judgments.
It makes no claim that `F` has an empty interpretation. The comparison does
not settle consistency of the unannotated profile with `trans_red` disabled.

### Set interpretation and native MLTT

`erasure` maps every annotated rule to the corresponding unannotated rule,
including substitution inside motives. `erase_proof` transports derivations.
The converse fails for the release by `no_empty` and `empty_inhabited`.

The [annotated interpretation](../../../Silmaril/Logic/Isabelle/Logics/CTT/Sets.lean)
uses the library's MLTT sets, function graphs, dependent pairs and recursion
on von Neumann naturals. Binary sums have disjoint tags. Identity requires
equal endpoints **and** membership in the stated carrier. `EqE` has no extra
typing premises. `sets_sound` proves local soundness for every annotated step,
including `trans_red`, since a graph contains its domain. `setModel_iff`
realizes this semantics in Pure. `setFragmentIso` identifies its observable
truth sets with their canonical expansions.

[`Native.Corresponds`](../../../Silmaril/Logic/Isabelle/Logics/CTT/Native.lean)
relates membership and typed equality over distinct native names to the
de Bruijn telescope. It covers products, abstractions, applications, dependent
sums, pairs, projections, naturals, native recursion with a function-valued
step, empty, unit and identity. The identity case requires endpoint typings
because native identity denotation ignores the carrier. Binary sums, general
split bodies and arbitrary native universes have no direct clause.

* `usesBelow` bounds the entire native judgment at zero universe levels.
  `satisfaction_iff` compares the expanded set model with native `ValidIn`
  for **any** universe lookup. It constructs matching valuations both ways.
* `toMLTT` selects a native representative for each represented quotation.
  This is a model-expansive comorphism from the common language with the
  graph model to [native MLTT(0)](../../../Silmaril/Logic/TypeTheory/ExtensionalMLTT/Finite/Thms.lean).
  `zeroTower` supplies an actual model. `entails_iff` borrows semantic
  consequence along this map. No bijection of all native sentences is claimed.
* `numeral_equality_iff` and `numeral_identity_iff` compare **proofs** with
  `ECtx.JEqB 1 ∅` for all closed numerals. The bound permits one universe
  inside native derivations. The compared sentences use none. The reverse
  directions use an actual one-level set tower. General MLTT proof reflection
  is outside this result.

[Examples](../../../Silmaril/Logic/Isabelle/Logics/CTT/Examples.lean) derive
`x : N ⊢ ⟨x,eq⟩ : Σ y : N. Eq(N,x,y)` in both CTT and native MLTT,
verify its satisfaction and compute a natural recursion by the two
computation rules.

### A sound fragment with unannotated lambdas

At the encoding signature, `Native.no_to_source` and `Native.no_from_source`
rule out a room morphism in either direction identifying the two sentences
for `0 : F`. All admitted release models satisfy it and every MLTT(0) tower
rejects it. Both model classes have explicit witnesses.

There is a positive comparison using the original lambda syntax.
[Uniform](../../../Silmaril/Logic/Isabelle/Logics/CTT/Uniform.lean) fixes
a domain `D` stable under substitution and renaming. Only `ProdI`, `ProdIL`,
`ProdC` and `ProdC2` are restricted. After restoring annotations, their
domain must be syntactically `D.type`. Codomains can still depend on the
argument. The restriction applies throughout a proof, including steps that
produce equalities for simplification. It leaves all three reduction rules
available with `red = true`.

* `proves_iff` compares the two **restricted** Pure presentations for
  arbitrary finite hypotheses. Restoration commutes with substitution,
  and erasure is a left inverse. `annotated_proof` also maps into the
  unrestricted annotated presentation.
* `fragmentIso` identifies the unfolded unannotated image with the restored
  image in the annotated institution. On models it uses the inverse image
  of each closed source theory under erasure, followed by canonical expansion.
* `proper` shows strict inclusion in the release axiom family. `no_empty`
  excludes every closed inhabitant of F. `native_iff` compares the expanded
  set interpretation with native MLTT on corresponding judgments. The numeral
  equality and identity proof equivalences also hold in this source fragment.
* At `D = naturals`, `diagonal` derives
  `λx. ⟨x,eq⟩ : Π x : N. Σ y : N. Eq(N,x,y)` with `trans_red` enabled.
  The Isabelle session replays the same term and dependent type.

## Cube

[The rules](../../../Silmaril/Logic/Isabelle/Logics/Cube/Syntax.lean) use
the [native PTS](../../../Silmaril/Calculi/LambdaCube/PTS.lean) syntax,
capture-avoiding substitution, β-conversion and specifications. `s_b` is
the sole sort axiom. In distinct-variable telescopes, `strip_s` and `strip_b`
support variable use and weakening when the domain has the indicated sort.
Both product and abstraction check the same pair of sorts. The product's
sort is the codomain sort. Abstraction checks the body separately.

| Isabelle locale | Native corner | Additional sort pairs besides `ss` |
|---|---|---|
| Base theory | `stlc` | None |
| `L2` | `systemF` | `bs` |
| `Lomega` | `omega` | `bb` |
| `LP` | `lambdaP` | `sb` |
| `LP2` | `lambdaP2` | `sb bs` |
| `Lomega2` | `systemFOmega` | `bs bb` |
| `LPomega` | `lambdaPOmega` | `sb bb` |
| `CC` | `cc` | `bs sb bb` |

Here `s` means star and `b` means box. `locales` and `institutions` are
functors. `presentation_le_iff` recovers the exact switch order and
conversion profile by inspecting individual **axiom clauses**.

* In both profiles, `beta_iff` recovers precisely compatible native
  β-conversion, with no η. The `.source` profile also rewrites the subject,
  type and context entries. For independently typable subjects
  `equation_source_iff` compares typed equations in both directions.
* In `.typed`, `pts_iff` compares all open PTS typing and typed equation
  judgments with Pure theoremhood. The [generation proof](../../../Silmaril/Proofs/Logic/Isabelle/Logics/Cube/Typing.lean)
  recovers both sort premises of an abstraction, even when native product
  formation is hidden under weakening or conversion.
* `pts_source` is one-way. The released rules type
  `(λx:□. *) · □ : □` by β expansion. No native PTS subject can contain
  `□`. The guarded witness rejects this judgment. Both profiles distinguish
  `*` and `□` in β equality.
* `fromPTS` uses the native `Semantics` interface with closed theories as
  models and is model-expansive. `witness_pts_iff` realizes native theoremhood.
  `systemF_iff` and `systemFOmega_iff` compare the separate-scope calculi
  over well-formed telescopes and bounded type variables. Fω uses β-only
  conversion. `native_sound` transfers guarded theorems to native models,
  including the [PER models](lambda-cube.md). No PER completeness is assumed.

[Examples](../../../Silmaril/Logic/Isabelle/Logics/Cube/Examples.lean) use
polymorphic identity in L2, its validity in the nontrivial combinatory term
model, and a countermodel to the expanded typing. The guarded base cannot
form the polymorphic identity type.

## Sources and checks

Lawrence C. Paulson, [*Isabelle's Logics*](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf),
24 October 2026, pp. 1–2 and chapter 5, especially figure 5.3. The manual
lists Cube as undocumented. The rule tables follow the release sources
[CTT.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/CTT/CTT.thy)
and [Cube.thy](https://isabelle.in.tum.de/repos/isabelle/file/Isabelle2026/src/Cube/Cube.thy).

The [SHA-256 manifest](../../../tests/isabelle/type-theories/sources.sha256)
identifies the manual and theories extracted from the
[Isabelle2026 Linux distribution](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026_linux.tar.gz)
(SHA-256 `858c995b32216b3876bf395c3be843147d1f1eee404bc6c958d7534ee335e48d`).
The Lean build does not require Isabelle. To repeat the independent replays,
set `ISABELLE_HOME` to the unpacked release directory.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.CTT.Audits +Silmaril.Logic.Isabelle.Logics.Cube.Audits
manifest="$PWD/tests/isabelle/type-theories/sources.sha256"
(cd "$ISABELLE_HOME" && sha256sum -c "$manifest")
"$ISABELLE_HOME/bin/isabelle" build -D tests/isabelle/type-theories
```

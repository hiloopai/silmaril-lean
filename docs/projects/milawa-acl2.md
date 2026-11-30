# Checked Milawa to ACL2 bridge

Import `Silmaril.Logic.Milawa.ACL2.Thms` through the opt-in `SilmarilMilawa` library.
The bridge uses the Milawa kernel API at
[`05f867239ee010920cf2c487be8e04dcd3ac95b8`][checker]
from [draft #5687][milawa]. It uses the checked ACL2 interfaces present at
[`ca95b3d58a39cdd8b0df9d74ccbdd1df9337080b`][acl2]
from [#5521][anchor]. The [Milawa replay manifest][manifest] identifies the external
source and event bytes by SHA-256.

## Admitted syntax and models

- A source variable must pass the kernel's `variableName` test and occur in the
  supplied scope. The scope has distinct names. Their positions give the ACL2
  sentence's finite variable context and allow an arbitrary assignment at those
  positions to be extended to a named valuation.
- A named call must pass `allowedCall`, which checks the kernel name predicate,
  excludes the reserved names and primitives listed in the code, and requires
  a spelling representable by the ACL2 standard symbol representation. The
  target presentation must declare the resolved name `MILAWA::<spelling>` at
  exactly the argument count. The kernel separately checks the arity in its own
  context for every accepted appeal conclusion. The dedicated package
  distinguishes these declarations from names in other packages. Resolving a
  symbol in a live ACL2 package environment is outside the bridge.
- Quoted `NIL`, `T`, and cons trees over those atoms translate recursively through
  ACL2's corresponding constructors. This includes dotted cons trees. The
  standard object model evaluates these constructors to the stock objects.
  Numeric quotations and other symbol quotations fail the guard, including
  within a cons. A valuation in the Milawa object model can still supply
  arbitrary Milawa objects.
- `PEQUAL*` becomes core equality. `PNOT* p` becomes `(if p nil t)`, and
  `POR* p q` becomes `(if p t q)`. Each formula evaluates to `T` or `NIL`.
  Named applications of source primitives such as `EQUAL` and `IF` are outside
  this profile. Applied lambdas fail at the pinned decoder.
- Instantiation uses the kernel's simultaneous, first-lookup substitution and
  its own binding checks. The bridge checks the resulting conclusion and any
  premises supplied through `accepted_of_premises`. An appeal can use intermediate
  formulas and unused replacements outside the translation fragment. A
  substitution that leaves an unsupported quotation in the conclusion causes
  translation to fail, even when the kernel accepts the appeal. This is
  semantic substitution transport through kernel soundness.

A `Correspondence` relates a kernel interpretation to a particular ACL2 model.
It requires an injective map of Milawa objects preserving `NIL`, `T`, and cons,
and commuting with each permitted named call on embedded arguments at its
declared arity. Injectivity lets the bridge reflect equality. `check_eval`
preserves and reflects satisfaction at every embedded assignment. Surjectivity
of the value map is the extra premise of `check_valid` for satisfaction over
all ACL2 assignments. `objectModel` supplies all these laws on the Milawa value
domain through the existing ACL2 core model API. The stock ACL2 carrier has
additional values. A full-domain application to a stock model needs its own
correspondence and coverage proof.

## Theorem direction and institution

`accepted_holds` takes an accepted appeal, a valid input context, a successful
conclusion translation, and a surjective model correspondence. It proves ACL2
sentence satisfaction. `accepted_of_premises` obtains context validity when
the checked translations of all the axioms and named theorems hold in the
corresponding model. `accepted_eval` gives the corresponding result at embedded
assignments with an injective map alone.

`accepted_leaf_derives` translates checked axiom and theorem leaves into ordinary
ACL2 hypotheses. `checked_reflexivity` derives any successfully translated
reflexive equality, and the regression admits one in a checked `Book`. The pinned ACL2 calculus supplies equality rules,
simultaneous substitution, modus ponens, and conditional equations for tests
that are `NIL` or `T` and for equal branches. A general syntactic replay would
need derived rules or new checked certificates for introducing the translated
Boolean schema and manipulating translated disjunctions, in particular the
two-premise disjunctive cut. The bridge establishes semantic transport for
these steps. Reverse proof reconstruction and stock ACL2 book emission are
outside this result.

The institution is the *scoped* fragment over the category of ACL2 presentations
and their body-preserving arrows. Its formula semantics uses equality,
negation, and disjunction as propositions over the presentation's admissible
ACL2 models. The comorphism to `ACL2.presentedInst` translates sentences and
uses the identity on models in each room. `check_map` shows that a successful
raw check is stable under a presentation inclusion. `ScopedFormula.sentence_map`
and the comorphism's naturality field show that translating and reindexing
commute. A bigger presentation can admit additional formulas. Satisfaction and
semantic entailment hold in both directions on translated sentences.
`semanticPiMap` is induced by the actual comorphism. `entails_of_pi_derives`
composes ACL2 π-soundness with semantic reflection when the premises and
conclusion are translated. Neither the signature category nor the comorphism
asserts a theorem about arbitrary Milawa contexts or all Milawa syntax.

## Verification

```sh
lake build --wfail SilmarilMilawa
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/milawa/ACL2Bridge.lean
python3 tools/milawa/replay.py
```

The bridge regression includes explicit rejections, an ordinary ACL2 checked
book, and an axiom audit. To run the bridge against both **original** appeals,
use the unchanged, manifest-verified event stream from
[the pinned public mirror][events].

```sh
events=$(mktemp)
curl -fsSL https://raw.githubusercontent.com/melvinzhang/milawa-on-jitawa/2e0928f66a86e87acf352fe77dd608de89e19017/100.events -o "$events"
printf '%s  %s\n' 9276e4033a726e9f108d033e5e4ebae280967b035d3853f9d1b7c57c321f09f7 "$events" |
  sha256sum -c - &&
  lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/milawa/ACL2Bridge.lean "$events"
rm -f "$events"
```

Both accepted VERIFY events carry checked translations with satisfaction in
the ACL2 core model over Milawa objects. The second uses the context produced
by the first. The executable replay is a regression against the pinned
external bytes. The bridge theorems are parametric in the decoded appeals.

The opt-in source tree is outside the default library globs, and
`SilmarilMilawa` is absent from the root Lake default targets. A scan of Lean
imports outside the opt-in tree and its tools and tests should return no
Milawa imports.

```sh
git grep -nE '(^|[[:space:]])import (all )?Silmaril\.(Logic|Proofs\.Logic|ProofFormats)\.Milawa(\.|$)' \
  -- '*.lean' ':!opt-in/milawa/**' ':!tools/milawa/**' ':!tests/milawa/**'
```

[checker]: https://github.com/hiloopai/silmaril-lean/tree/05f867239ee010920cf2c487be8e04dcd3ac95b8/opt-in/milawa
[milawa]: https://github.com/hiloopai/silmaril-lean/pull/5687
[acl2]: https://github.com/hiloopai/silmaril-lean/tree/ca95b3d58a39cdd8b0df9d74ccbdd1df9337080b/Silmaril/Logic/ACL2
[anchor]: https://github.com/hiloopai/silmaril-lean/pull/5521
[manifest]: ../../tools/milawa/sources.json
[events]: https://github.com/melvinzhang/milawa-on-jitawa/blob/2e0928f66a86e87acf352fe77dd608de89e19017/100.events

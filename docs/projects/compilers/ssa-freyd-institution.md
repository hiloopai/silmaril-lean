# Neel Krishnaswami’s λ_iter and λ_lab as equational institutions

Neel Krishnaswami wrote *ssa-v2*, including the calculi, translations,
equational proofs and term model used here. See the
[attribution and permissions notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party
provenance. This extension adds Silmaril proofs over the unchanged port.
It makes precise which judgments an inverse must retain.

Import [`Silmaril.SSA.FreydInstitution.Thms`](../../../Silmaril/SSA/FreydInstitution/Thms.lean).
Names below are in `Silmaril.SSA.FreydInstitution` unless qualified otherwise.

## What is invertible?

In an equation, keep the typing judgment and replace **each endpoint**
by its class under Krishnaswami’s derivable equality. An equation still
has an ordered pair of endpoints, even if it is false in some model.

| Languages | Result |
| --- | --- |
| Impure λ_iter and regions with one exit `.arr A` | `Models.dispatchEquivalence` is an isomorphism in `CoIns`. Every region of this shape is allowed. |
| All λ_lab terms and impure λ_iter terms indexed by their λ_lab judgment | `Models.equivalence` is an isomorphism on native equations. `Models.linkedEquivalence` retains the local signature and link. |
| Impure λ_iter and all λ_lab terms, dropping the exit and label indices | `Models.retract` gives D after C. `C_D_iff` characterizes exactly the fixed points in the other direction. |

For an exit tree `L`, context `Γ` and region or label index `P`, the
encoded type is `Tm S .imp (P.ext Γ) L.erase`. A label with argument
tree `M` adds an input of type `M.erase`. `restore` runs C with the
identity dispatch on `L` and tabulates over the extra input in the label
case. `D_restore` and `restore_D` prove the two round trips in `SSA.Eqv`
and `SSA.LEqv`. Thus `codeEquiv` covers **all** computations at that
encoded type. Its inverse requires no choice of representatives.

For example, two unit exits and a single exit carrying a sum of units
have the same erased type. Start with the reflexive equation on a left
injection and restore it with the two-exit tree. Applying D then C
changes its judgment to the one-exit tree. `D_not_injective` proves the
collision for every signature. This limits unindexed institution
inversion and is compatible with the source round trips at fixed indices.

## Signature changes and actual models

* `D_natural` and `restore_natural` compare actual signature substitution
  before and after translation. `mapCode` transports the extended
  context and erased result type. `codeEquiv_natural`, `inverse_natural`
  and `equations_natural` give equality on classes. Signature maps need
  not be injective.
* `directSem`, `labelSem` and `encodedSem` evaluate representatives
  using `Interp.interp` or `Interp.interpL`. Soundness makes this
  well-defined. `interp_restore` identifies the resulting morphisms
  using `Interp.ofExt`. The syntactic Freyd model turns semantic
  equality into the derivable equations used in the inverse and
  naturality proofs.
* `Models` takes a contravariant functor of model categories with a view
  of each object as an indexed Elgot Freyd interpretation. Viewing a
  reduct must give restriction of that interpretation. The inverse
  comorphisms act by identity functors on these entire categories.
  `family b` uses the discrete categories of interpretations in the
  chosen backgrounds. `isos K` uses the groupoids of effect
  isomorphisms over a fixed distributive cartesian value category.
  `direct_iso`, `label_iso` and `encoded_iso` prove satisfaction
  invariant under those isomorphisms.
* `freyd_C`, `freyd_D`, `freyd_CIsos` and `freyd_DIsos` give
  commuting squares of comorphisms with the existing
  [linked translations](ssa-equations.md). `Models.projectDirect` and
  `Models.projectLabel` quotient endpoints and inline the link.
  `Models.encode_inline` and `Models.decode_inline` compare the
  linked and native isomorphisms.
* `Models.entails_C`, `Models.entails_D` and `Models.entails_encode`
  preserve and reflect semantic consequence with arbitrary premises.
  For **all small backgrounds**, `direct_valid_iff`, `label_valid_iff`
  and `encoded_valid_iff` identify unconditional validity with endpoint
  equality. `encoded_linked_iff` tests equality after inlining. A
  restricted family need not separate classes.

## Source correspondence and scope

In *Proofs for the notes on λ_iter, EEC† and the label calculus*
(`notes/proofs.md`), §§5.1–5.4 and 6.7–6.8 give semantic and syntactic
round trips. The source files `lean/SSA/Trans/Dispatch.lean`,
`Denot.lean` and `RoundTripLab.lean` in the same directory supply
dispatch, tabulation and interpretation laws. §§9.1–9.2 and 9.5
correspond to `lean/SSA/Trans/Equivalence.lean` and
`lean/SSA/Complete/Complete.lean`. The port already proves
`SSA.Eqv.iff_C`, `SSA.LEqv.iff_D`, `SSA.complete_iff` and
`SSA.Syn.interp_eq_iff`. The institution isomorphisms, signature
naturality and exact obstruction above are new.

D returns impure computations. The inverse uses the dispatch
continuation. These results assert neither a pure-value inverse nor
reflection for arbitrary continuations, literal inverses on raw syntax,
or completeness from extra axioms. They concern the intrinsic
λ_iter/λ_lab calculi. The separate NativeEquations and CompiledInstitution
developments address source program equations and compilation.

## Check

```sh
lake build --wfail +Silmaril.SSA.FreydInstitution.Thms
for path in Silmaril/SSA/FreydInstitution/*.lean Silmaril/Proofs/SSA/FreydInstitution/*.lean; do
  lake env leanchecker "$(echo "${path%.lean}" | tr / .)" || exit 1
done
```

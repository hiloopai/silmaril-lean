# Products and coproducts of institutional theories

A theory is a signature with a semantically closed set of sentences. A theory
morphism is a signature map that sends each source sentence into the target
theory. This API extends the existing theory category and uses the semantic
specifications from [PR #5731](https://github.com/hiloopai/silmaril-lean/pull/5731)
as inputs through `Spec.closure`.

| Scope | Product apex | Coproduct apex |
| --- | --- | --- |
| Fixed signature `Σ` | Intersection of the two closed sets | Semantic closure of their union |
| Varying signatures | Over a signature product, the intersection of the two inverse images under sentence translation | Over a signature coproduct, the semantic closure of the union of the two translated sets |

In a fixed signature, `Theory.Fiber I Σ` is the complete lattice of closed
sentence sets, viewed as a thin category. Its inclusion into `Theory I` sends
each subset proof to a morphism over the identity of `Σ`. The two explicit
constructions are `Theory.Fiber.productFan` and
`Theory.Fiber.coproductCofan`, with Mathlib `IsLimit` and `IsColimit` witnesses.

In the total category, `Theory.productFan` and `Theory.coproductCofan` take
explicit signature fans and cofans. If the input has the relevant universal
property, its mediating map also mediates upstairs. For the product, its
translations lie in both inverse images, which are closed by the satisfaction
condition. The coproduct specializes `Theory.liftedCocone` and its universal
property. The empty presentation and the theory of all sentences give the
left and right adjoints to `Theory.forget`. As a result,
`Theory.hasBinaryProduct_iff` and `Theory.hasBinaryCoproduct_iff` characterize
existence for each pair of theories by existence for their signatures.

The [examples](../../../Silmaril/Logic/Institution/Theory/Examples.lean) check
that the intersection of the propositional theories of `p` and `¬p` omits
`p`, while their closed union entails falsity. They also check an
equational closed union that entails `x = z` from `x = y` and `y = z`. In the
total propositional category, an identity-legged fan over a two-variable
signature fails the product property because a cone can rename the variables
differently along its two legs. Over the actual product and sum signatures,
the examples check consequences involving both components, satisfaction along
a theory projection, and transport of a colimit to semantic specifications
along the existing equivalence.

## Reproduce

From the repository root with the pinned toolchain, run

```sh
lake build --wfail +Silmaril.Logic.Institution.Theory.Examples +Silmaril.Logic.Institution.Thms
make check CHECK_TARGETS='+Silmaril.Logic.Institution.Theory.Examples +Silmaril.Logic.Institution.Thms'
```

The public declarations are in [Theory.Defs](../../../Silmaril/Logic/Institution/Theory/Defs.lean)
and [Theory.Thms](../../../Silmaril/Logic/Institution/Theory/Thms.lean).
The existing general colimit theorem formalizes Goguen and Burstall’s
translated-union construction (§2.4, Theorem 11). The semantic specification
comparison uses Goguen and Roşu’s equivalence (§3.1, after Definition 3.4).
Both references have pinned artifacts in [references.bib](../../../references.bib).

- Joseph A. Goguen and Rod M. Burstall, *Institutions: Abstract Model Theory for
  Specification and Programming* (1992). [DOI](https://doi.org/10.1145/147508.147524)
- Joseph Goguen and Grigore Roşu, *Institution Morphisms* (2002).
  [DOI](https://doi.org/10.1007/s001650200013)

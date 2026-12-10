# Sail 2017 closed effects

Gray et al., [*The Sail instruction-set semantics specification language*,
March 15, 2017, §4.5, pp. 18–19](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf#page=18)
(PDF SHA-256 `97d4361a8b3f40ec1d405525832ed7ad06f80be7143421ec3f246675bd800a49`)
requires exact agreement of an explicit function declaration with the
possible effects of the body. [§§6.3–6.4](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf#page=27)
cover function annotations and purity of top-level value definitions.

## Contract

Import [`Silmaril.SSA.Sail.Structured.Effects.Thms`](../../../../Silmaril/SSA/Sail/Structured/Effects/Thms.lean).
The namespace is `Silmaril.Sail.Structured.Effects2017`.

* `Closed.Has` interprets `pure`, finite sets and binary union by membership.
  `Closed.mem_toList` relates the executable enumeration to that meaning.
  Repetition and order have no effect on membership.
* `Closed.isPure_iff` characterizes the absence of any effect.
  `checkDeclaration_pure_iff` connects explicit `pure` to that condition.
* `checkCompatible_iff` proves that two finite inclusion checks implement
  pointwise equivalence. `checkDeclaration_iff` additionally requires every
  declared effect to be supported in a source annotation.
  `checkDeclaration_false_of_mismatch` rejects a discrepancy in either direction.

For possible effects `{rreg} ⊎ {wmem}`, declaring only `{wmem}` omits a
register access. Declaring `{rreg, wmem, barr}` adds a barrier. Both fail.
A top-level let can use `Closed.isPure` on its RHS summary. No expression
typing or inference is performed. In particular, omission of an annotation
is outside this API. It does not turn an absent annotation into explicit
`pure`.

## Alphabet and version boundary

* `rreg`, `wreg`, `rmem`, `wmem`, `wmea`, `wmv`, `barr` and `depend`
  distinguish register and memory accesses, address announcement,
  value-only write, barrier and dynamic footprint recalculation.
  The effective-address tag is spelled `wmea` in §4.5 and Appendix A.2.
  [Figure 2](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf#page=6),
  §4.2.4 and the [same-day lexer](https://github.com/rems-project/sail/blob/3519cfe79e70c805185eeec3df508534c73b5579/src/lexer.mll#L115-L126)
  use `eamem`. This profile uses one tag, `.wmea`.
* The grammar glosses `undef` as an undefined-instruction exception. The
  accompanying prose attributes it to the `undefined` literal. Keep
  `undef`, `nondet` and `escape` distinct. The guide discusses undefined
  values in §5.4 and models architectural undefined behavior with `exit`
  in §5.5. None of these tags implements an operational interpretation.
* `unspec` is listed as unsupported. `lset` and `lret` are internal.
  Exact comparison works on all 14 tags. The source declaration profile
  rejects these three and does not silently discard internal effects from
  a supplied set. Constructing the externally visible summary is the
  caller's responsibility.
* [Sail 2 at e9e7eb3](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/parser.mly#L183-L185)
  deprecates explicit annotations and
  [tracks a different alphabet](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/effects.ml#L54-L71).

The profile uses Lean's finite list inclusion. Repository
[region effect bounds](../../../../Silmaril/Semantics/Region/Effects/Defs.lean)
and [monadic observers](../../../../Silmaril/Semantics/Effects/Defs.lean)
require an operational interpretation. No result here certifies the
supplied summary against executions. Effect variables, polymorphism,
parsing, handlers, patterns, records and typed undefined values remain
outside this slice.

## Check

```sh
bash scripts/check-layout.sh
lake build --wfail +Silmaril.SSA.Sail.Structured.Effects.Thms +Silmaril.SSA.Sail.Structured.Effects.Tests
```

# Normalizing named λRTL regions into λSSA

Normalization gives an isomorphism of institutions for **both execution
and denotation** when programs are identified by their observable meaning.
The two isomorphisms commute with adequacy. This holds for
[acyclic regions](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Thms.lean)
and for [regions with nested self-recursive handlers](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Institution/Thms.lean).
The [cyclic CFG result](rtl-ssa-adequacy.md) concerns a different compiler
and a different lexical interface.

```text
      RTL execution ─────── opIso ───────▶ SSA execution
            │                                    │
     rtlExecution.iso                     ssaExecution.iso
            │                                    │
            ▼                                    ▼
      RTL denotation ────── denIso ──────▶ SSA denotation
```

In each header, `square` equates the composites as natural isomorphisms of
room functors. [`inCoIns`](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Observation/Thms.lean)
packages each arrow as inverse institution comorphisms and preserves composition.

## What the inverse preserves

Fix registers `V`, labels `L`, a value carrier `α` and a lawful monad `M`.
Registers and labels have decidable equality. Signatures vary the primitive
alphabet `F` along **all** functions. Models form a discrete category and
reducts precompose the primitive interpretation. All four arrows preserve
signatures and models. Expanding registers to `V × ℕ` changes the program
syntax without changing `F`.

* In each corner, two programs agree if their computations of type
  `M (L × α)` are equal for every pair-lawful model and every common input
  `σ : V → α`. This retains effects represented by `M`. The final register
  file is hidden. A dead write can change that file without changing the class.
* A sentence compares two classes. In one model it holds if the chosen
  relation `R` holds on their computations for every common input.
  `Translation.sat_iff` gives preservation and reflection. One can choose
  equality or refinement without changing the program classes.
* The SSA side admits every dominance-scoped tree with a version-zero
  input context. `Lexical.eval_zero` allows arbitrary initial values at
  other versions. `lower` uses the existing
  [finite-support renaming](../../../Silmaril/SSA/LambdaRTL/RoundTrip/Thms.lean)
  to keep version zero and assign fresh original registers to other names.
  This noncomputable inverse uses `Infinite V`. Forward correctness and
  adequacy work with finite registers too. `Translation.classEquiv` gives
  both inverse laws on individual classes.

### Arbitrary acyclic SSA contexts

The existing [`versionCoHom`](../../../Silmaril/SSA/LambdaRTL/Version/Institution/Defs.lean)
targets an institution that also allows independent nonzero inputs.
A read of register `(x, 1)` can distinguish two environments identical
at version zero. No normalized program can do that. In the other direction,
different raw RTL contexts can have exactly the same translation.

[`Judgements.quotientIso`](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Judgements/Thms.lean)
uses the existing `Inst.quot` on `rtlObsL` and `ssaL`. Here **judgements**
are identified when exactly the same models satisfy them for the fixed
`R`. Lowering renames the context and both trees together. Every assignment
on this finite support extends to an original store, preserving correlations
between the two sides. `quotientIso_hom` and `quotientIso_inv` identify the
arrows with the descended raw comorphisms. `rtl_sat_execute` and
`ssa_sat_execute` characterize both original satisfaction predicates by
execution. This coarser quotient makes no pointwise claim about independent
nonzero inputs. The structured square uses the pointwise quotient. The
original `Loop.Institution.loopSSA` and `loopRTLObs` range over all models,
including ones in which tuple decoding fails.

## Why execution matches denotation

The existing compositional `evalRTL` passes the jump-site store to a
handler. `evalObs` projects away the final store. `evalSSA` uses the
definition-site environment extended by the incoming argument. Unversioned
overwrites can separate these interpretations.

* Acyclic execution runs `CFG.run` on `CFG.flatten` for each tree.
  `CFG.run_flatten` proves full store agreement and embeds external exits
  in the left summand. The internal-path fallback in `execute` is immaterial.
  SSA scoping gives agreement with the lexical reading. The forward map
  runs the existing `Version.versionTop`.
* [Structured execution](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Execution/Thms.lean)
  installs jump continuations. `exec_eq_bind` proves adequacy even for
  effectful continuations on full transfers. The
  [structured versioner](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Thms.lean)
  agrees literally on embedded acyclic trees. Its loop handler keeps the
  live-in layout in scope on back edges. The pair law
  `unpair (pair a b) = pure (a, b)` makes decoding transparent.
  Elgot naturality and pure uniformity transport the iteration from
  argument and store to argument and packed live-ins.
* Both loop interpretations use the same lawful Elgot iteration. For
  `Part`, the independent [finite execution rules](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Partial/Defs.lean)
  use primitive outcomes and inductive back edges.
  [`returns_versionTop_iff` and `no_return_iff`](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Structured/Partial/Thms.lean)
  cover successful runs and absence of a result. Undefined primitives and
  divergence both give `Part.none`. General Elgot models carry no such
  finite-run assumption.

## Reproduction

```sh
make check CHECK_TARGETS=+Silmaril.SSA.LambdaRTL.Version.Equivalence.Examples.Thms
```

The [regressions](../../../Silmaril/SSA/LambdaRTL/Version/Equivalence/Examples/Thms.lean)
include an overwrite across a join, a failing pair decoder, an SSA binder
outside the compiler image, a malformed operand and an infinite self-jump.
In `incrementLoop`, the handler overwrites a live-in and jumps back.
RTL and normalized SSA return word 1 on the second invocation. The
unversioned lexical reading repeatedly sees word 0 and diverges.

# Binary label meet for chains of handlers

[Neel Krishnaswami’s question][question] in *ssa-v2* is whether two
equations of the same labels at the same exits imply their equation
at the meet of the entry records. See `notes/lab-assertions.md` §4.11
and `notes/lab-assertions-theory.md` §1.9 at
[`1eabe0e321b0c303a8405ad3c13431e4d40012a0`][pin].

**For finite chains of handlers, [`SSA.HandlerChains.meet`][api] derives
the equation under the checks below.** It can construct a third label
when neither proof’s intermediate label accepts the union. Unrestricted
meet remains open, even for the single-location inputs used here.
For the other record equation, see [hiding a witness by reversible
observation](../witness-views.md).

For proofs with arbitrary cuts, see [meet and hiding across scheduler
choices](scheduler-records.md). The tests there apply to the endpoints.

## Try the one-cell example

In an empty data context, [`cell i`][cells] admits a singleton containing
i at any address. The location argument need not name that cell.
The [generic selector fails][selector] on 0 and 1.
Here is the union equation for [two specific labels][example].

```lean
module
import Silmaril.SSA.HandlerChains.Examples.Thms

open SSA SSA.Ref SSA.HandlerChains

example (φ ψ : Fx) :
    D (SSA.Std.specs ℕ) (.eqLab Cells.Out (label Cells.left) (label Cells.right)
      (.arr RecordBasis.Example.Loc Cells.both (φ.both ψ))) :=
  Cells.joined φ ψ
```

[`Cells.result`][witness] gives both premises and this conclusion.
Each proof uses transitivity through a label that checks for its own
color. `no_reuse` excludes typing either middle label on the union
at any exit refinement of that shape, mode or grade. `new_cut` types
the third label and derives both comparisons. `distinct` distinguishes
it from both endpoints and both supplied middle labels.

Both endpoints acquire a cell at the argument address and then pass
unit. On an input at key 9 and argument 6, `sample` witnesses ordinary
returns adding 6 ↦ 8 for either color. `returns` requires a free address.
The acquisition may block. The equation requires no such free address.

## When to use the rule

* The endpoints share a finite [list of jump sorts][walk]. A stoup
  let supplies the next handler as the exit of a lambda. That handler
  starts in the original data context. The final region and exits L
  are arbitrary.
* At each jump at least one endpoint has a [supported sender][defs].
  The side may switch. Use loop-free ordinary code on existing cells
  (read, write and free), optionally preceded by inhales. Every offered
  value and heap must use only names supported by the offer family.
* Each premise is an [`Outer StageRule`][outer] proof. Exclude
  `andBeta1`, `andBeta2`, `arrEta`, `stoupBetaLab`, `fixBeta`,
  `fixUnique` and `fixSim` along label equations. Transitivity and
  stoup congruence can use unrelated cuts and interfaces.
  All [123 rules][rules] remain available below typings and region equations.

Entries `arr A P φ` and `arr A Q ψ` give
[`arr A (P.or Q) (φ.both ψ)`][meet] with L and both programs unchanged.
Effects can be changed on equations. No new totality guarantee follows.

## Why the new label works

Write the endpoints as a sender followed by handlers, `(f,h)` and
`(g,k)`. Suppose f is supported. [`extract`][api] recovers a chain
of comparisons from each proof. [`through_cross`][api] factors the
union comparison through `(f,k)`. The [proof][merge] uses two
interfaces for the same jump.

1. Compare h and k recursively on the union of f’s two least
   postconditions. [`typ_least`][least] uses a return representative
   fresh for the context and frame. Cancellation gives the same
   residual heap for every candidate predicate. Reconstruct f’s typing.
2. Compare f and g by region disjunction and [change of exits][exits].
   Here the union of the **last** interface from each proof admits both
   senders and k. Compose the two equations by label transitivity.

For ordinary nonallocating code, see also [WitnessCuts.Binary][prior].
The second jump here uses an inhale and forgets the location argument.

**Where extraction fails.** In [`Limit.both_cases`][witness] a handler
discards opposite tags. Stoup β and arrow β give the union equation.
Any walk preserving that jump would force the senders to agree.
`no_walk` rules this out on every inhabited input. This is a failure
of the method. The example satisfies meet.

## Calculus and checks

The [base calculus][base] comes from Krishnaswami’s
`lean/SSA/Ref/Sound.lean` at `80df7eaef18731316a51ccf036a32b6eb662b033`.
Use an infinite name type with decidable equality, `HeapTypicality.effects` and the [five
standard contracts][specs]. Their region-equation table is empty.
`extend` lifts these derivations to a larger table. For comparisons
using added equations, `meet_with_table` needs their validity and
walks with both endpoint typings **derived** at each region step.
`meet_heap` supplies validity for the [released heap schemas][heap].
There is no general extraction from that table or proof of existential hiding.

```sh
mod=Silmaril.SSA.HandlerChains.Examples.Thms
make check CHECK_TARGETS="+$mod"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/handler-chains/Client.lean
lake env leanchecker --fresh "$mod"
node tests/ssa/krishnaswami/check_docs.cjs
```

The [named client][client] combines unrelated cuts directly.
Krishnaswami wrote the calculus and soundness proofs. The construction
and examples here are independent Silmaril contributions under
[MIT][license]. See the [upstream notice][notice] for attribution
and terms of the earlier material.

[question]: ../current.md#remaining-proof-questions
[base]: ../release.md#base-19-record-equations
[pin]: ../../../../NOTICES/KrishnaswamiSSA/README.md#the-current-model
[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[license]: ../../../../LICENSE
[api]: ../../../../Silmaril/SSA/HandlerChains/Thms.lean
[defs]: ../../../../Silmaril/SSA/HandlerChains/Defs.lean
[walk]: ../../../../Silmaril/SSA/HandlerChains/Walk/Defs.lean
[least]: ../../../../Silmaril/SSA/HandlerChains/Walk/Thms.lean
[merge]: ../../../../Silmaril/Proofs/SSA/HandlerChains/Merge.lean
[example]: ../../../../Silmaril/SSA/HandlerChains/Examples/Defs.lean
[witness]: ../../../../Silmaril/SSA/HandlerChains/Examples/Thms.lean
[client]: ../../../../tests/ssa/handler-chains/Client.lean
[cells]: ../../../../Silmaril/SSA/RecordBasis/Example/Defs.lean
[selector]: ../../../../Silmaril/SSA/RecordBasis/Example/Thms.lean
[outer]: ../../../../Silmaril/SSA/RecordDerivations/Defs.lean
[exits]: ../../../../Silmaril/SSA/RecordSaturation/Thms.lean
[prior]: ../../../../Silmaril/SSA/WitnessCuts/Binary/README.md
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
[meet]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Assn/Defs.lean
[specs]: ../../../../Silmaril/SSA/Krishnaswami/Std/Specs/Defs.lean
[heap]: allocation-congruence.md

# Equations up to representation havoc

**Neel Krishnaswami** designed λ_lab, the nominal heap semantics and the
theory morphisms in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source and attribution notice](../../../NOTICES/KrishnaswamiSSA/README.md).
In `notes/lab-assertions.md` §4.9, equality up to η means equality after
substituting η for the stoup (the available exit labels). Section 7, H2,
asks for this equality when implementations may change a representation.
`notes/lab-assertions-theory.md` §7.1 leaves this version open.
The results below are new Silmaril proofs for a class of layouts. The
[exact implementation theorem](ssa-implementation-maps.md) is unchanged.

## Example

A known-value read and a direct return agree on a one-cell heap. Represent
that cell by the same cell plus an owned cache slot of unspecified contents.
Implement the read by a load followed by a write of the loaded value to the
slot. Implement the direct return without a write.

| Observation | Read and refresh | Direct return |
| --- | --- | --- |
| Initial memory | data 0, cache 1 | data 0, cache 1 |
| Raw result | returns 0, cache 0 | returns 0, cache 1 |
| After η | returns 0, cache unspecified | returns 0, cache unspecified |

The [cache proofs](../../../Silmaril/SSA/RepresentationHavoc/Cache/Thms.lean)
use the actual `Std.model` read and write steps. `Cache.after_havoc` proves
both partial typings and equality of the entire outcome sets for arbitrary
frames, locations and values. Separation enforces distinct addresses.
`Cache.counterexample` refutes raw agreement, with addresses 0 and 1 in
the empty frame. `Cache.cached_implements` composes the load and refresh
simulations. This example supplies a pair of regions directly. It does
not redefine the standard primitive or claim that a write is read-only.

## Semantic transport

The [definitions](../../../Silmaril/SSA/RepresentationHavoc/Defs.lean) and
[theorems](../../../Silmaril/SSA/RepresentationHavoc/Thms.lean) are in
`SSA.Ref.RepresentationHavoc`. Fix one model and signature. The input
layout extends public ownership `P` by `Q`. At an exit `x`, `represented L D`
extends `L.at γ x` by `D.at γ x`. The private assertion can depend on
the tag and returned value. Products and the empty stoup are supported.
`eta_den` identifies the generated label with Krishnaswami's `havocT`
followed by a return of the same exit.

For `regionEq`, start with `EqReg L r s P`. Prove `Implements P Q D`
separately for each program and its implementation. For every environment
and split of memory, the source runs on public ownership plus the ambient
frame. The target also owns the private part. The obligations in `Matches`
refer only to the two raw runs of **one** program.

* The target is fault-free. Divergence is possible on exactly the same inputs.
* Each target exit representative whose bound names avoid the environment
  splits into a source result heap and a member of the selected private
  assertion. The source outcome retains the exit and name restriction.
* Every source outcome has such a target representative.

The model must be equivariant, invent no unbound names and satisfy W1
(support of a join is the union of supports). `Precise D` requires a
determinate exhale for each exit. It allows many possible private heaps.
`strip_returns` derives the unique public remainder. `strip_out` lifts
this to arbitrary restricted outcomes and divergence by decomposing bind.
`strip_typ` recovers the original framed postcondition. The two decoded
programs now agree by the source equation. Reinhaling the same predicate
gives `EqReg (represented L D)` at `P.star Q` after actual `RTm.ssubst`.
`labelEq` does the same pointwise on input labels.

With W2 (compatibility after fresh renaming), `eta_total` proves total
validity at the unrestricted effect and `eta_idem` proves idempotence.
The removed resource witnesses room for the refill. `upToUse` permits a
typed continuation that absorbs the reset on every frame. Unrestricted
continuations may inspect the private state.

## Action maps and derivability

The [action interface](../../../Silmaril/SSA/RepresentationHavoc/Actions/Thms.lean)
uses `ImplementationMaps.Syntax.term`.

* `derivedRegion` and `derivedLabel` accept source `Der` equations, W2,
  valid source specifications and axioms, and individual simulations.
  Their conclusions are semantic equations. They require no exact target
  axiom transport.
* `chainEq` builds both simulations by induction from `Chain` certificates
  for exits, pure lets and action calls. For each call prove `Tracks` for
  the retained primitive or the substituted implementation body. The two
  prefixes must each have a unique unrestricted nominal outcome, preserve
  the frame and neither fault nor diverge. `tracks_bind` composes these
  certificates. `simulates_bind` permits a more general suffix.
* `introAfter` and `useAfter` prove the syntactic rules of §4.9 by
  stoup-β and congruence with explicit typing premises. `opAfter` uses
  the action and logic obligations of the exact map to prefix a derivation
  under a weakened stoup. `sletAfter` composes two up-to derivations when
  the translated continuation under the final reset absorbs the intermediate
  reset. These four results conclude `Der` and work for arbitrary supplied
  stoups, including η.

The semantic theorem uses Krishnaswami's sequential `Machine.out` observation.
It distinguishes fault, possible divergence and successful outcomes. Blocked
branches contribute no success and have no independent flag. The theorem
does not give total typing or effect preservation of the implementations.
The input/output representation adds a separated footprint. It does not
change data sorts or recode the public heap. Arbitrary loops and nondeterminism
can be handled by proving `Matches` for the whole run. There is no general
induction over all `Der` rules from up-to axioms alone, automatic loop
simulation, or concurrent interference theorem here.

## Verification

```sh
lake --wfail build +Silmaril.SSA.RepresentationHavoc.Thms \
  +Silmaril.SSA.RepresentationHavoc.Actions.Thms \
  +Silmaril.SSA.RepresentationHavoc.Cache.Thms
```

To inspect the kernel dependencies in Lean, import the two leaf headers.

```lean
import Silmaril.SSA.RepresentationHavoc.Actions.Thms
import Silmaril.SSA.RepresentationHavoc.Cache.Thms

open SSA.Ref.RepresentationHavoc
#print axioms regionEq
#print axioms labelEq
#print axioms eta_total
#print axioms eta_idem
#print axioms chainEq
#print axioms sletAfter
#print axioms Cache.after_havoc
#print axioms Cache.counterexample
```

# W2: actual Core trap-family termination and observation equality

Continues [#10008 finite target reflection](wasm-v1-reflection.md).
Public API: `Silmaril.Wasm.V1.SOS.Termination.Thms` (opt-in).

## Domain and conclusion

For every host-function carrier H and prefix length n, the **actual** Core entry
is `Reflection.entry H n`, definitionally
`(Transport.initial ({} : V1.Execution.Store H) n).toLime.toCore`.
The target profile is Profile.spec and target host is explicitly noHost.
Initial store, native preparation, allocated closure and module are unchanged
from the genuine nop-prefix/unreachable TrapStart family in #9991/#10008.
The predecessor discharges mapped initial WF and instantiation bounds, and real
native/Core instantiation controls remain. No fabricated preparation, target
execution premise, comparison runner or new fixture module is introduced.

New theorems prove:

* `descent`: **every actual Core Step** from a residual configuration stays in
  the residual invariant and strictly decreases a natural-number rank;
* `reachable`: every actual finite execution from the mapped entry ends at one
  of those residuals, with rank bounded by the initial rank;
* `no_divergence`: actual Core infinite traces are impossible from every residual;
* `entry_no_divergence`: in particular, the actual mapped entry does not diverge;
* `behaviour_iff`: for **every** observation label b, with no excluded label,
  `b ∈ Core.behavioursOf .spec noHost entry ↔ b = Behaviour.traps`;
* `behaviours_eq`: the actual public Core observation set is exactly
  `{Behaviour.traps}`.

This closes #10008's target-divergence gap **on its restricted mapped-entry
domain**. It is not unrestricted W2 completion or arbitrary-host reflection.

## Actual residuals and well-founded proof

`config` describes real Core residual configurations, using the original mapped
entry's store and frame throughout. It is an invariant over native Core
configurations, not a replacement transition relation. Every transition premise
is the existing Core.Step; no chosen-run transition function is assumed.

| Residual | Actual code, schematically | Rank |
| --- | --- | --- |
| invoke | ref.func-address; callRefType actual-defined-type | n+4 |
| body k | FRAME 0 (LABEL 0 (nop^k; unreachable)) | k+3 |
| labelTrap | FRAME 0 (LABEL 0 TRAP) | 2 |
| frameTrap | FRAME 0 TRAP | 1 |
| done | singleton TRAP | 0 |

The V1 invoke is mapped to an **administrative function-address reference** plus
`callRefType`, not left as a native invocation and not confused with an extra
plain ref.func instruction. Public `Step.callRef_wasm_inv_exact` inverts this
actual pair using the real address-zero store lookup and actual defined-type
expansion. It enters the actual saved Wasm closure with the real call frame and
label. All local/allocation/type facts used here reduce or come from the public
FuncType expansion theorem; no host-answer hypothesis is added.

Nop-prefix and unreachable inversion use public noHost `Step.decomp`,
`fnv_headDec`, `fnv_bubble`, and primitive-family shape theorems. This accounts for
all instruction-context splits and delegated primitive rules, not merely the
intended step constructor. Empty value prefixes are recovered from the actual
first-non-value decomposition. The bubbling alternative is impossible here.

Public `Step.label_inv` and `Step.frame_inv` enumerate context steps and **all**
exit rules. Local exit lemmas exclude values, branches, returns, tail calls,
exceptions and traps at a nop/unreachable/label head. On trapped residuals the
only exit is the actual trap-label/frame rule; stepping the singleton inner trap
is impossible. Public `not_step_trap` also handles terminal instruction contexts:
Core's trap-instrs and ctxt-instrs premises do not authorize an empty-context
self-step. Redundant derivations cannot create a nondecreasing transition.

Each of the five active phases has its successor exhaustively characterized.
Natural-number strong induction then unfolds an **arbitrary actual infinite
Core trace**, applies descent to its first Step, and contradicts the induction
hypothesis on the strictly smaller residual rank. This is not an inference from
a finite trap witness, finite-result uniqueness, fuel exhaustion, or source
no-divergence. The phase invariant may overapproximate reachability; termination
is proved for all of it.

Finally the existing behavioursOf definition is split into finite results and
actual Diverges. #10008 supplies the exact finite-observation theorem; the new
well-founded proof eliminates the divergence disjunct. Set extensionality yields
the literal public observation-set equality.

## Limits and preservation

No arbitrary-compatible-target-host erasure is included. The noHost public
step-decomposition interface sufficed, so **no shared adapter/semantics edit or
postulated interface was needed**. No legitimate self-step or alternative defeats
this restricted theorem. The tests include an unrelated real noHost loop whose
Core execution does diverge, showing the conclusion is not a global noHost claim.

The new inverse/denotation theorem is about the definitionally mapped prepared
entry. It does not silently identify arbitrary Core.Instantiate-produced entries
with that entry. Real Core.Instantiate followed by Steps to trap is still tested
through the unchanged predecessor. No equality of arbitrary source/Core raw
states or primitive step counts is claimed. The rank is a termination measure,
not a runner fuel budget or a new cross-language step-count contract.

No roots/default exports, runtime/host semantics, ToCore, dependency locks or
region dependencies changed. /work/repo is untouched.

## Reproduction and controls

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.Termination.Tests Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.Termination.Tests +Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Tests: zero/four-nop observation-set equalities; no divergence/returns/exceptions;
actual callRefType entry, contextual nop and unreachable reductions, label/frame
trap propagation and no terminal self-step; arbitrary reachable-step descent;
genuine native Instantiation and separate actual Core Instantiate/Steps; genuine
unrelated noHost loop divergence. All eight predecessor test roots, including
success/failure/fuel and finite-reflection controls, are retained unchanged.
Eleven public API transitive axiom audits must contain only propext,
Classical.choice and Quot.sound. These are focused checks, not a full local suite.

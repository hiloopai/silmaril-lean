# W2: first finite Core result reflection

Continuation of [prepared transport](wasm-v1-transport.md), installed #9991.
API: [Reflection/Thms](../../../Silmaril/Wasm/V1/SOS/Reflection/Thms.lean).

## Exact, narrower target domain

The entry is definitionally the existing mapped native prepared nop-prefix trap
entry `(Transport.initial {} n).toLime.toCore`, for arbitrary host-function
carrier H and prefix length n. Source preparation/validity and allocation are
actual predecessor theorems. There is no new Wasm fixture, target entry model,
comparison runner or target-execution premise.

**The target host is explicitly noHost.** This is a non-vacuous subdomain of
#9991's compatible-host domain, not the entire arbitrary-compatible-target-host
domain. Native/Lime1 noHost compatibility with this target is discharged by the
predecessor. Core profile is Profile.spec, original store is empty, and the
predecessor proves all mapped initial well-formedness and instantiation bounds.

## Target-side reasoning and new conclusions

The public Core.Inversion header exposes actual transition inversions, but raw
administrative Step is not asserted deterministic. In particular trap/context
rules can have different administrative derivations. The public
Core.Entry.Determinism and Core.Entry theorems instead give uniqueness of
**finished executions** at the deterministic numeric profile with noHost, and
profile transfer for whole actual noHost paths from profile-free configurations.
Neither theorem is a host-schedule uniqueness theorem.

`free` proves profile-freedom of both the mapped entry code and its **stored
allocated closure**, for every n. Entry is the existing ref.func-address plus
typed call_ref pair; the stored body is exactly n nops followed by unreachable.
No numeric/grow/NaN-sensitive operations occur. Thus every actual Profile.spec
noHost finished path transfers to the deterministic numeric profile, where
Entry.finishes_unique applies. This is reasoning about all target paths, not
reusing the source uniqueness assertion as a target hypothesis.

The actual trap path comes from #9991's forward transport, not from an assumed
normal form or fabricated execution. Consequently:

* `finishes_unique`: any two finished target paths have the same entire final
  target state and result, without asserting unique intermediate steps;
* `result_iff`: an actual finite target result exists iff it is trap, excluding
  **all Core values** (not just numeric values) and exceptions;
* `finite_observation_iff`: the finite target observation denotation is exactly
  the singleton Behaviour.traps;
* `behaviour_iff`: for every observation label b distinct from Behaviour.diverges,
  membership in the existing Core.behavioursOf is iff b = Behaviour.traps;
* `behaviour_cases`: every existing target observation is trap or divergence;
* `native_result_iff`: a target finite result at a translated runtime result
  exists iff the real native module instantiates with that result and the exact
  actual prepared native store/instance. No assumed native execution is added.

The label-side condition b ≠ diverges is **not an assumption that execution
terminates**. It states the domain of the named finite-observation iff. The
source/target finite-result iff is genuinely stronger than forward preservation:
it eliminates alternative target returns and throws on this domain.

Both native and actual Core instantiation remain certified by the predecessor
and exercised unchanged here. The new inverse concerns the definitionally mapped
prepared entry. It does not silently identify an arbitrary Core Instantiate
bridge-produced entry with that entry, nor invert all Core instantiations.
There is no raw equality asserted between source and Core state or step counts;
whole-target-final-state uniqueness compares two target finished paths only.

## Explicit remaining interface/proof boundary

No new target no-divergence theorem is claimed. Finished-result uniqueness does
not itself prove absence of infinite runs. The source's native no-divergence
cannot be reflected by the forward adapter. Thus this does not claim complete
Core.behavioursOf singleton equality or full W2 closure.

The chosen public uniqueness toolkit requires noHost. It does not directly
apply to #9991's arbitrary compatible target host (compatibility with an empty
source host puts no restriction on extra target-host answers). This is a limit
of this proof interface, **not** a demonstrated extra behavior of the actual
mapped family, whose allocated callee is Wasm code. Core callRefHost and
callRefHostDiv are the constructors an extension must exclude at every reachable
call: noHost makes them impossible immediately, but arbitrary target hosts need
an explicit argument that those constructors cannot be reached.

The proposed minimal extension, before any shared change, is a local reachable
host-erasure lemma: every target Step reachable from these host-free mapped
closures is also a noHost Step. A separate well-founded rank/inversion theorem
over the actual expanded Core residuals is needed to exclude infinite paths.
Public call_ref/label/frame inversions may suffice to prove both locally; no
claim that shared edits are necessary is made. No shared file was changed to
postulate either interface. Arbitrary-host finite reflection and target divergence
exclusion remain open rather than being assumptions of these results.

## Checks and scope

Tests include n=0/4 target traps, exclusion of all value returns and throws,
existing named non-divergence observations, target final-state uniqueness,
reflection to genuine native Instantiation, and retained actual Core
Instantiate/Steps evidence. An unrelated empty-code noHost entry really returns
values, documenting that the family restriction is substantive. The noHost
negative host-response control and predecessor fuel/success controls remain.
No synthetic evaluator or fuel-based divergence argument is introduced.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Eight API theorem boundaries have transitive allowed-only axiom audits. These
are focused checks, not full local make check. Opt-in only; no shared
semantics/runtime/ToCore/default exports/dependency locks changed. Fresh isolated
base `fbb74eff9d`; original checkout untouched.

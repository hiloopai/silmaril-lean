# W2: exhaustive target classification for the exact add-global policy

Opt-in API: `Silmaril.Wasm.V1.SOS.MutationClassification.Thms`.
Closes the precise target-side gap left by
[HostMutation](wasm-v1-host-mutation.md) (#10068), not arbitrary mutation.
The subsequent [reusable caller policy theorem](wasm-v1-caller-policy.md)
abstracts reply-dependent post-stores under explicit adequacy/adapter obligations;
this exact add-global policy is a proved instance.

## Same actual domain; stronger conclusions

Uses exactly the existing HostMutation.coreHost A D/runtimeHost A D, actual
#9979 CallerStart module (import0, defined void start1 with body `[call 0]`),
Unit carrier, Profile.spec, original one-host input store and positional import.
The host is reached at the **allocated two-function store**. Its exact reply
adds the fresh mutable i32 global9 and returns trap iff A. Explicit host
divergence iff D is independent; returns and divergence may coexist.

For EVERY actual admitted Core Instantiate entry c, arbitrary final state d and
Core result res, `instantiated_finishes_iff` proves:

```lean
Entry.Finishes .spec (HostMutation.coreHost A D) c d res ↔
  A ∧ d = config Phase.done ∧ res = Result.trap
```

This fixes the **entire final Core state**, not only the intended result or the
bridge-produced witness. It excludes all Core returned lists (including empty,
foreign refs and other Core-only values) and all exceptions. It proves actual
successor/run existence in the converse, using the genuine predecessor adapter
witness, not an expected target execution premise.

`instantiated_projection` gives every actual finite finish the exact reached
Core store/frame, global `(mutability,value)` projection `[(var,i32 9)]`, function
count 2 and inequality from the actual allocated pre-host store. This projection
is no longer restricted to the chosen bridge witness.

Independently, `instantiated_divergence_iff` proves actual Core divergence iff D.
Thus `instantiated_behaviours` gives the exact public observation set for all A/D:

```lean
behavioursOf .spec (HostMutation.coreHost A D) c =
  {b | (b = Behaviour.traps ∧ A) ∨ (b = Behaviour.diverges ∧ D)}
```

| Reply A | Divergence D | Exact observation set |
|---|---|---|
| false | false | empty |
| true | false | singleton trap |
| false | true | singleton divergence |
| true | true | trap and divergence |

All four combinations are regression theorems. Actual admission is non-vacuous
even with no replies; native finite-result and divergent Instantiation reflection
are stated for every admitted Core entry. These are now all-result reflection,
not just #10068's trap-existence lemma. Neither reverse direction is inferred
from asymmetric forward host compatibility.

## Exact local Core invariant, including changed post-reply phases

`reachable` proves that every actually reachable configuration is one of these
seven states, and that reaching a post-reply phase entails A:

| Phase | Rank | Store and code |
|---|---:|---|
| start | 6 | actual instantiated `call 1`, allocated pre-host store |
| invoke | 5 | address1/callRefType in allocated pre-host store |
| call | 4 | FRAME0/LABEL0 around `call 0`, allocated pre-host store |
| host | 3 | FRAME0/LABEL0 around address0/callRefType, allocated pre-host store |
| label | 2 | actual `coreChange` store, FRAME0/LABEL0 around trap |
| frame | 1 | SAME actual `coreChange` store, FRAME0 around trap |
| done | 0 | SAME actual `coreChange` store, singleton trap |

All retain the concrete caller frame. The invariant names the raw **Core-local**
store `after := HostMutation.coreChange CallerTransport.store`. No raw native/
Core equality is inferred from an erased adapter relation. For this exact fixed
input/admission/policy, **no target paths can end in different raw Core stores
with only the same projection**: full final-state equality is proved. That
stronger conclusion follows from actual constructor inversion and the exact
pointwise host outcome, not from erasure injectivity. It says nothing about
arbitrary erased-related initial Core stores or arbitrary compatible hosts.

`post_reply_step` proves LABEL/FRAME transitions preserve this changed store and
caller frame for **any host**, because their code contains only trap and has no
host call. LABEL and FRAME exit inversion is store-independent, so the actual
global change does not invalidate those administrative rules. The terminal trap
cannot step. `post_reply_no_divergence` excludes infinite cleanup paths even
when D is true: D self-steps exist only at the pre-reply host phase.

## All actual rules, not the intended path alone

Pre-reply resolution reuses #10056's actual call/call_ref/context inversion.
New callout inversion uses the real Core host rules and exact policy to force
either the specific global-changing trap reply or the genuine D self-step.
LABEL and FRAME inversion exhaust contextual steps and every exit constructor;
stepping inside trap code is impossible. The context frame cannot supply another
store mutation, exception, branch, tail call or administrative stutter.

`next` covers every actual Core Step, preserves admitted phases and gives rank
descent or D. When D is absent every step strictly descends. Strong induction
unfolds arbitrary actual infinite traces to exclude divergence, independently
of finite uniqueness/success, source no-divergence or fuel. When D holds, the
existing genuine native/Lime1/Core divergent instantiation bridges construct the
actual infinite target run. Finite-run classification is a separate induction
on actual Steps followed by terminal-code inversion.

Reuse adds six explicitly coordinated, opt-in CallerTransport public wrappers:
start/invoke/call successor, host-context inversion, label-result exit and
frame-result exit. Each points to an existing proof. No prior proof bodies,
statements, runtime/adapter/host/semantics/default/root/region/dependency changed;
no other-topic Proofs/Raw import. There was no semantic mechanism obstruction.

## Retained controls and limits

The actual both-adapter store-changing witness remains, and its produced final
state is now checked against the universal classification. Missing reply reaches
the real parked host and blocks only when neither A nor D; it is not trap or
divergence. D enables a real self-step and can coexist with finite returned trap.
The new enabled-reply/D=false theorem excludes actual divergence, while D=true
post-reply cleanup still cannot diverge. Destructive empty-store replies remain
incompatible with every target host at the proved-WF allocated two-function
store. Prior raw-arity blocking/direct-host contrast and native success/trap/
loop/fuel controls remain rechecked.

This closes the exact #10068 A/D policy's classification, not arbitrary mutable
hosts or overwrite of existing imported/module globals. Mutation still adds a
fresh host global, not a Wasm global.set. General store extension, broader bodies,
arbitrary erased-related initial targets and unrestricted W2 remain open. No
cross-language primitive-step count or raw-state equivalence contract is added.
`/work/repo` remains untouched.

## Reproduction

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.MutationClassification.Tests
```

Focused warning-fatal and make check roots: MutationClassification plus all
fourteen predecessors (HostMutation, CallerTransport, HostTransport, Success,
Instantiated, Termination, Reflection, Transport, CallerStart, HostStart,
TrapStart, FamilyInversion, NopFamily, NoStart), each `.Tests` and `+`-prefixed in
CHECK_TARGETS. Twenty-nine public API transitive axiom audits allow only propext,
Classical.choice and Quot.sound: 23 new and six factored exports. Local checks
are focused, not full repository make check. Exact ready-head applicable CI
gates, fresh no-Starlark-window check, one guarded non-admin merge and independent
actual installed replay are required. Installed replay removes affected artifacts
and reports dependency reuse honestly.

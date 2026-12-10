# W2: actual defined void caller of an imported host

Opt-in API: `Silmaril.Wasm.V1.SOS.CallerTransport.Thms`.
Uses the genuine #9979 [CallerStart](wasm-v1-caller-start.md) module, and reuses
#10045's [exact same-store host policy](wasm-v1-host-transport.md).

## Exact domain and result

Carrier Unit, supplied void host at address zero, positional import `[func 0]`,
Core Profile.spec. The native input store is the real one-host store from
HostTransport. Source is exactly CallerStart.sourceModule: imported function
index zero, plus an allocated void zero-local defined start at index one whose
body is `[call 0]`. Its allocation produces a **two-function** store. The host is
called in that allocated store, not in the original one-host input store.

R is an arbitrary predicate on native Runtime.Result, and D is an independent
host-divergence proposition. Both native/Lime1 and Core hosts are precisely the
same-store exact policies from #10045. No determinism, totality, selected reply
or implicit result typing is assumed. Existing asymmetric adapter compatibility
is discharged by the predecessor; the reverse direction still relies on the
separate explicit **pointwise adequacy** of the policy, not forward simulation.

For **every actual admitted Core Instantiate entry c**, the public observation
set is exactly:

```lean
{ b | (∃ r, R r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour)
      ∨ (b = Behaviour.diverges ∧ D) }
```

Here VoidResult means trap or **empty** returned values, not a synthetic unit
value. Actual finite-result and divergent native Instantiation reflection are
proved as iff statements, with the exact allocated native store/module. No
reply-typing hypothesis is needed for this correctly filtered equivalence.
All target finite results are classified, including exclusion of foreign Core
values/exceptions under the exact policy. Actual divergence is exactly D.

## Critical raw non-void reply: Core really blocks too

No target/source mismatch was found on this policy/domain. Instead the concrete
actual Core behavior is proved exhaustively. For a raw reply `[i32 7]`:

1. actual Core Instantiate starts at `call 1`;
2. that resolves to address one and its actual callRefType;
3. call_ref enters the real allocated Wasm closure, FRAME 0 / LABEL 0 around
   `call 0`;
4. the imported call resolves, and the actual host returns its same allocated
   store with raw non-void values;
5. LABEL removes itself, leaving exactly
   `FRAME 0 {actual caller frame} [CONST I32 7]`;
6. this reached frame has **no actual Core Step**. It is not a trap or success.

The exact code, two-function allocation, real path and universal stuckness are
regression tests. The old native unsupported trace reaches its real blocked
frame too; its mapped concrete configuration is definitionally this Core frame
(test proved). By contrast, the **same raw policy** at #10045's direct imported
start really returns the nonempty list because no defined caller frame exists.

This conclusion was not presumed from native blocking. Public Core frame_inv
and all FrameExit constructors are inverted. Core frame-vals requires returned
value count equal to frame arity, so a nonempty list cannot leave arity zero.
Stepping inside result code is impossible, and branch/return/tail-call/throw/
trap exits cannot masquerade as that numeric result. LABEL result exits preserve
the raw list without enforcing the frame's arity; this intermediate distinction
is included explicitly.

## Minimal contract and terminal distinctions

`returns_void_iff` identifies native CallerStart.ReturnsVoid at the **reached
allocated store** with `∀ r, R r → VoidResult r`.
`no_frame_blocks_iff` proves that this is exactly necessary and sufficient for
**every allowed return's residual frame to have a step**. Under that contract,
`behaviour_iff_of_void` removes the VoidResult filter and obtains the unfiltered
reply-image observation classification. This is not host totality, not a
no-divergence hypothesis, and not required for the filtered native/Core iff.

Without the contract, `terminal_cases` exhaustively separates all actual
reachable terminal states:

* absent replies: parked host call, no R reply and no D;
* unsupported raw reply: R r, non-VoidResult r, reached frame blocked;
* supported result: R r and VoidResult r, completed result code.

Absent replies and unsupported replies can both yield empty observation sets,
but are different actual residuals. Explicit divergence instead has a genuine
host self-step and an actual infinite path; it may coexist with any returns,
including blocked ones. No finite fuel outcome is called divergence.

## Actual instantiation, all paths and adapters

Actual Instantiate.run is inverted through all empty initializer relations;
real allocModule? computes the exact saved closure, store and resolved module.
Preparation bridge proves admission for **any host**, even one with no replies.
Validation/import/preparation and all concrete Core instantiation bounds are
proved from existing source theorems. Returned/divergent instantiation bridges
are exercised through both genuine adapters. They use the exact host reply at
the **allocated** store; the old input store is not substituted at the call.

The actual phase invariant covers start resolution, Wasm invocation, inner call,
parked host, returned LABEL, returned FRAME and completed result. Every Step
preserves the invariant; in the absence of D its phase rank strictly decreases.
Well-founded induction excludes infinite paths when D is false. When D holds,
the genuine native/Lime1/Core divergent instantiation bridges construct actual
Core divergence. Finite result exhaustion follows from all reachable phases,
not only the intended forward witness. The public behavioursOf boundary combines
these finite/infinite classifications without an execution/termination premise.

Reuse is opt-in only: HostTransport exports its generic same-store callout
inversion at an arbitrary allocated store and two proved representation
injectivity lemmas. Termination.frame_label_inv is generalized from noHost to an
arbitrary host (its proof is purely structural). No shared adapter/runtime/host/
semantics/default/root/dependency/region change, no synthetic comparison runner,
and no other topic's Proofs/Raw import. /work/repo remains untouched.

## Scope and checks

This is not arbitrary-host or mutable-store equivalence. Exact pointwise
same-store policies, one imported void host and the actual fixed defined caller
are substantive restrictions. The earlier destructive-store native cases are
not claimed to transport; #10045's adapter incompatibility control remains.
Broader bodies, general host/store extension and unrestricted W2 remain open.
No equal cross-language step-count contract or general raw-state equality.

```sh
lake build --wfail Silmaril.Wasm.V1.SOS.CallerTransport.Tests Silmaril.Wasm.V1.SOS.HostTransport.Tests Silmaril.Wasm.V1.SOS.Success.Tests Silmaril.Wasm.V1.SOS.Instantiated.Tests Silmaril.Wasm.V1.SOS.Termination.Tests Silmaril.Wasm.V1.SOS.Reflection.Tests Silmaril.Wasm.V1.SOS.Transport.Tests Silmaril.Wasm.V1.SOS.CallerStart.Tests Silmaril.Wasm.V1.SOS.HostStart.Tests Silmaril.Wasm.V1.SOS.TrapStart.Tests Silmaril.Wasm.V1.SOS.FamilyInversion.Tests Silmaril.Wasm.V1.SOS.NopFamily.Tests Silmaril.Wasm.V1.SOS.NoStart.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.CallerTransport.Tests +Silmaril.Wasm.V1.SOS.HostTransport.Tests +Silmaril.Wasm.V1.SOS.Success.Tests +Silmaril.Wasm.V1.SOS.Instantiated.Tests +Silmaril.Wasm.V1.SOS.Termination.Tests +Silmaril.Wasm.V1.SOS.Reflection.Tests +Silmaril.Wasm.V1.SOS.Transport.Tests +Silmaril.Wasm.V1.SOS.CallerStart.Tests +Silmaril.Wasm.V1.SOS.HostStart.Tests +Silmaril.Wasm.V1.SOS.TrapStart.Tests +Silmaril.Wasm.V1.SOS.FamilyInversion.Tests +Silmaril.Wasm.V1.SOS.NopFamily.Tests +Silmaril.Wasm.V1.SOS.NoStart.Tests'
```

Twenty-seven transitive API axiom audits: 23 new public boundaries, three factored
HostTransport helpers and the generalized Termination inversion. Allowed only
propext, Classical.choice and Quot.sound. Mixed trap/void/raw-return/divergence,
actual raw blocked state/native correspondence, missing reply, genuine
bridge-produced trap/divergence, all-entry classification and exact no-block
contract controls. Twelve predecessor roots retain native host, trap, success,
loop, destructive-store, fuel and negative controls. Focused checks, not full
local make check.

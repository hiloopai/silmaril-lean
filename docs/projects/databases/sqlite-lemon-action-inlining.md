# Linking and inlining driver actions

C4's `Program`, `ProgramBag` and `Behavior` support the one-level linking
profile in `Silmaril.Machine.DriverBag.Inlining`. A caller uses
`Located Site Actions` as its import signature. Its requests carry a site ID
and a typed action request. The reply type depends on the action request.
Callers may give two calls to the same action distinct IDs or share an ID
across branches to select those occurrences together. The inliner uses a
finite set of the supplied IDs, including calls inside Lean continuations.
[C4 driver bags](sqlite-lemon-driver-bags.md) ·
[Definitions](../../../Silmaril/Machine/DriverBag/Inlining/Defs.lean)

`Bindings` supplies a provider body for each located request, including its
argument values. Each body is a `Program Base` returning the caller's original
reply type. `Bindings.link` interprets the abstract call by actually running
that body against the supplied base environment. It threads the provider's
final world into the continuation and preserves the separate totality
guarantee. `Program.inline` and `ProgramBag.inline` replace selected caller
wrappers with those bodies and keep the other wrappers in the linked term.
`Bindings.linked` handles both base requests and the retained wrappers.
Provider bodies in this profile use base imports, which can still be open.
Recursive action linking and native code validation are further obligations.
[Definitions](../../../Silmaril/Machine/DriverBag/Inlining/Defs.lean)

## Observations and finite masks

With the empty marker function, ordinary observations are the provider's
ordered effects, typed results and final world. `Program.inline_runs_iff`
preserves these and `Program.inline_total_iff` accounts for every possible
provider return. `ProgramBag.inline_refines` gives the C4 refinement used to
transport an ordinary client contract via `Contract.Correct.of_refines`.
[Inlining theorems](../../../Silmaril/Machine/DriverBag/Inlining/Thms.lean)

The visible policy additionally appends a completed-call marker containing the
site, typed request and typed reply after a wrapper's effects. The theorem
`Program.inline_visible_runs_iff` says an inlined return is possible exactly
when a linked source return has the same result and world and projects to that
trace. The projection filters selected markers and keeps every ordinary effect
in order. A client that observes the removed markers must use this projection
when comparing executions.
[Inlining theorems](../../../Silmaril/Machine/DriverBag/Inlining/Thms.lean)

For the lattice of finite hidden-site masks, `TraceEvent.keep_union` and
`TraceEvent.keep_inter` give the join and meet laws for retaining observations.
`TraceEvent.hide_union` gives the corresponding join law on ordered traces.
Filtering by the union has the same result as applying both filters to the
same trace. These laws apply to the masks on one fixed linked observation
model. Applying a second syntax transformation or deriving a new binding
requires its own correspondence.
[Mask theorems](../../../Silmaril/Machine/DriverBag/Inlining/Thms.lean)

The regression calls the same provider twice with the same argument and
different site IDs. Inlining only the first site retains both state-dependent
effects and only the second wrapper's marker, and the original unfiltered
trace cannot be observed after that transformation.
[Regression and axiom audit](../../../Silmaril/Machine/DriverBag/Inlining/Checks.lean)

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.DriverBag.Inlining.Checks
make check CHECK_TARGETS=+Silmaril.Machine.DriverBag.Inlining.Checks
```

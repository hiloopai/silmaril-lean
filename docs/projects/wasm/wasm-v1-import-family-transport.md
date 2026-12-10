# Checked import-family portable finite bridge

API: `Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Thms`.
Base: [admission/constructive execution](wasm-v1-import-family.md) and
[exact Core finite classification](wasm-v1-import-family-finite.md).
The independent [Core divergence theorem](wasm-v1-import-family-divergence.md)
is retained but is not used to prove this finite bridge.

## Scope and result

Every `k < 2^32`, schedule `List (Fin k)`, exactly k distinct contiguous imported
void hosts, checked call indices, one defined void start at **k**, the canonical
input store/supplied imports, and `.spec`. Start k is not schedule length.
Returned replies have the installed numeric-values/trap image. No new runtime,
semantics, host, adapter, ToCore, region or dependency definitions are changed.
All proof/definition/header/audit/test modules for this topic are new.

`transported_finish` takes an **actual native Instantiation**, uses **both existing
finite adapters**, native→Lime1 then Lime1→Core, and obtains an actual Core finish
plus the existing erased-store relation. The genuine Core admission produced by
the adapters is canonicalized using installed admission inversion, including the
proved supplied-list translation. Admission inversion is not execution inversion.

`projected_instantiation_iff` combines that forward transport with the installed
exact **arbitrary actual Core SOS finite classifier** and a separately supplied
consistent returned reverse lift. For any predicate P on the common Core store
representation and any native result r:

```
(∃ nt, actual native Instantiation ... nt ... r ∧
       P ((nt.mapCode V1.Func.toLime).toCore))
↔
∃ ct, actual policy Outcome ... ct r ∧ VoidResult r ∧ P (erase ct)
```

The entire Core endpoint is retained by the installed classifier; this bridge
compares it to native only **through erasure/the common representation**. It
does not assert raw store equality, erasure injectivity or equality between
arbitrary native and Core metadata.

`finite_iff` is portable finite **result existence**, not native raw-state
execution inversion. Its necessity transports the arbitrary native run,
classifies the actual Core run, then reconstructs a consistent native history.
It does **not** recover the original arbitrary native raw trace or claim that
the reconstructed native endpoint equals its original raw endpoint.
`module_exact` handles the actual native preparation/module identity separately.
`projected_finish` reconstructs actual native Instantiation for **every genuinely
admitted Core entry and actual supported finite finish**, preserving the final
related erased store, frame and result.

## Same already-selected endpoint

`StoreRel ns cs := erase cs = (ns.mapCode V1.Func.toLime).toCore`.
`ReplyLift` is separate from both unilateral forward contracts:

- actual successful Core history has pending head `i : Fin k`, remaining tail,
  preserved prefix p and reached store cs;
- **for every already-chosen ns** with an actual native history at the SAME
  pending head/tail/prefix and `StoreRel ns cs`;
- each policy reply r/poststore ct lifts to an actual `src i ns [] (.returned nt r)`
  with `StoreRel nt ct`.

No endpoint is reselected to fit a later reply. `segment_lift_from` inducts over
the **Core policy segment**, starting at an arbitrary already-selected *noninitial*
native endpoint. At each step its induction hypothesis's produced endpoint/history
is passed directly to the next lift. `history_lift` specializes at genuine prepared
initial stores. `outcome_lift` threads successful replies then lifts the trap at
that same produced endpoint, or finishes the completed values history.
Installed constructive native SOS proofs turn those histories/outcomes into
actual native execution/Instantiation; no synthetic evaluator/preparation/run
field or standalone native SOS necessity induction is introduced.

Native and Core precise lookups concern **only the actual next unresolved token
at its actual reached store**. They are independent of adapter contracts,
StoreWF and function-type-frontier preservation. The `_of_after` theorem needs
new lookup only after successful **nonfinal** replies, for the actual next head;
final/trap cleanup needs none. All callees receive []; prefixes survive successful
calls and reply values append in order. Trap discards prefix and pending tail.

## Inhabited model and controls

The installed code-polymorphic host appends fresh mutable i32 global `10+i.val`
and returns a policy result at the current global count. This is fresh append,
**not global.set, module-global mutation or arbitrary overwrite**.

For all k/replies/schedules, the new proofs discharge both forward contracts,
Lime returned-store WF/function-type-frontier preservation, erasure/bump square,
separate ReplyLift at every already-selected related native endpoint, and the
required precise lookups (installed lookup proofs). Lime→Core matching is proved
for **every erased-related Core store**, not just a chosen execution endpoint.
`runtime_projected_iff` discharges all generic bridge obligations for this model.

Actual k3 schedule `[0,2,1,0]` has start3 versus schedule length4:

- Actual changing-store supported native **success** for empty replies, related
to Core final globals `[10,12,11,10]`; all-k success is also tested, including k0/1/2.
- `mixed_threaded_return` first obtains a native endpoint through history lifting
at prefix[0]/Core store[10], then **passes that produced endpoint** to the next
actual token2/[] callback. It returns201, preserves/appends prefix[0,201], reaches
the next actual native body, and proves precise token1 identity at its produced
store, related to Core[10,12].
- `mixed_return_lift_from` works for EVERY such already-selected actual endpoint;
`mixed_suffix_lift_from` extends it through **two** further successful calls
(201 then102), keeping the initial chosen endpoint fixed and threading the
intermediate one. These are actual raw history/prefix witnesses, not claims that
nonempty word replies pass the void FRAME. The retained universal word exclusion
is independent of these witnesses.
- `mixed_trap_lift_from` lifts actual token1/count2 trap at the already-produced
prefix[0,201]/related store[10,12]. `mixed_trap_reflection` constructs an actual
native trap Instantiation at a store related to Core[10,12,11], skips final0 and
clears prefix/tail using installed actual cleanup. No post-trap lookup is assumed.
- `forward_lookup_not_lift` provides **both forward contracts and both precise
lookups**, but no ReplyLift: target additionally permits empty replies while
source word host cannot return [] at the actual initial native history/token0/
store. This is an inhabited actual endpoint/reply, not a foreign-store or
inconsistent-history counterexample. Actual source word-prefix/frame executions
and genuine Core admission are retained/tested.

## Boundaries

No global native divergence, D lifting, native/Core existing-public-observer
agreement, infinite adapter theorem, standalone native raw necessity induction,
original raw-trace extraction or raw cross-language store equality. No arbitrary
bodies, token carriers, input stores/profiles, import alias/reordering or
unrestricted Wasm/W2 theorem. Return, trap, unsupported raw arity, blocking,
admission failure, D and fuel exhaustion remain distinct.

The [native divergence/existing-observer successor](wasm-v1-import-family-native-divergence.md)
now closes the checked-family native D and existing-observer deferral under both
forward contracts, precise lookups, this consistent returned ReplyLift and a
SEPARATE DLift at every SAME already-selected actual native endpoint/head token/
store. It combines actual native prefixes/infinite suffixes and both infinite
adapters with the independent Core classifier. Existing native/Core behavioursOf
mapped equality applies to every actual admitted entry. Inhabited k3 success+D,
wrong-token/same-store, completed/post-trap D and no-response controls, and
both-forward+ReplyLift/failed-DLift independence are formal. Existential native
site reconstruction is not original raw-trace extraction; native raw necessity,
raw cross-language equality and arbitrary Wasm remain unclaimed.

## Reproduce

Use pinned public Lean/dependencies (`lake-manifest.json`):

```sh
lake build --wfail +Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Tests
make check CHECK_TARGETS='+Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Tests'
```

`Audit.lean` prints all35 public theorem transitive axiom closures. Focused
regressions retain the preceding29 roots as well as this new root. No `sorry`,
new `axiom` or `native_decide`; allowed axioms remain only `propext`,
`Classical.choice`, `Quot.sound`. Dependency/unaffected caches may be reused;
installed replay must freshly rebuild every new/directly changed Lean module.

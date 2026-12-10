# Live lifetime producer chain

This pinned replay checks the four pointer producers feeding Load 5 / Kill 4
in the standalone lifetime probe. It extends the existing opt-in [occurrence
join](cerberus-bmc-lifetime-join.md) and [Create origin
capture](cerberus-bmc-lifetime-origins.md). It does not run on the writable-global
reader or touch the retained enumerator model.

## What is checked

Resolve the local and global Create binders from their rooted translated AST
nodes and require each positive Create's singleton `ICreate` map row. Resolve
the installation from the actual initializer result, and the weak RHS from
the actual `pure(g)` and its expression-map entries. Binder handles come from
`sym_expr_table`; Create and expression result handles come from `expr_map`
using the actual nodes' UIDs. The origin capture independently checks those
Create pointers against the allocation metadata bases.

Use `Expr.equal` on **both operands** of the unique equality with each LHS in
`final_state.bindings`, the exact list already passed to `Solver.add`. The slots
are reported after selection by handle identity; they are not used to choose
or reconstruct the bindings.

| Zero-based slot | LHS | RHS handle |
| ---: | --- | --- |
| 20 | local Create binder | local Create expression, allocation 2 |
| 33 | global Create binder | global Create expression, allocation 1 |
| 34 | installed global symbol | initializer result, identical to slot 33's LHS |
| 6 | reader weak binder | `pure(g)`, identical to slot 34's LHS |

The weak and local LHS handles must be the existing occurrence join's
translated operands. That join has already required translator ↔ emitter ↔
installed provenance-leaf identity for the ordered Load 5 / Kill 4 candidate.
No SMT symbol print name is used to establish identity.

On the **original final pre-enumeration SAT checkpoint model**, evaluate both
sides of each equality with completion disabled. Require ground `Ptr_PNVI`
with integer provenance and ground `Addr_PNVI` with integer index, equal whole
pointers on the two sides, and provenances 1 (global) and 2 (local). These are
the four live checks corresponding to `Translated.Producers`. This is a
checked native replay, not a verified Lean decoder or a general Raw/SMT
simulation. It does not equate SMT indices to Raw addresses or change `Prepared`.

**Negative control:** in a private copy of the binding list, redirect only the
weak binding's RHS from the installed global symbol to the global Create
binder. The two handles are distinct, both give the same whole pointer, and
the replacement equality evaluates to `true` even without completion. The
same binding matcher rejects the private copy. The real list, endpoint leaves,
solver assertions, and model are untouched.

## Reproduce

Use Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. In a clean disposable
checkout apply these repo patches from `tools/cerberus-bmc/` in order:

1. `typed-profile-v1.patch`
2. `lifetime-typed-v1.patch`
3. `lifetime-origin-v1.patch`
4. `lifetime-vc-v1.patch`
5. `lifetime-join-v1.patch`
6. `lifetime-producers-v1.patch`

Rebuild the pinned BMC binary (`dune build -j 8 backend/bmc/main.exe`) and run:

```sh
tools/cerberus-bmc/check-lifetime-producers-v1.sh "$CERBERUS_PIN" "$NEW_OUTPUT_DIR"
```

The command fails unless the five existing captures match their fixtures and
the live chain and negative control pass. The producer check is enabled only
when both the existing origin export and lifetime join are enabled; without
the origin export the prior standalone join stays unchanged. The check adds no
solver assertion, model acquisition, or enumeration step.

- Patch SHA-256: `302a079720c6b5dc0596dc0704eec2ba482b80a5756ec009410849719ee061d5`
- Successful producer record SHA-256: `3de8efb197d2fa590800d6eb218e4311b8deb6879e4118962f227cf5a4ebc672`

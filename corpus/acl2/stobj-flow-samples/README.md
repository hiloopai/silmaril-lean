# ACL2 8.7 stobj flow over the existing SIL-TOY stobj

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver with the
certified `std/util/bstar` book.

## The samples

`tests/logic/acl2/stobj-flow-samples.lsp` reuses the existing `SIL-TOY`
`defstobj`. `check_stobj_flow.py` checks that its `TOY-SCALAR`,
`UPDATE-TOY-SCALAR` and `SIL-TOYP` bodies, formals and stobj signatures
are identical to those in the pinned `toy-defstobj` export.

ACL2 admits three definitions:

| Definition | Body | ACL2 status |
| --- | --- | --- |
| `SIL-TOY-BUMP` | `(update-toy-scalar (binary-+ '1 (toy-scalar sil-toy)) sil-toy)` | guards verified |
| `SIL-TOY-REBIND` | `(let ((sil-toy (update-toy-scalar '1 sil-toy))) (update-toy-scalar '2 sil-toy))` | guards verified |
| `SIL-TOY-NIL` | `(update-toy-scalar 'nil sil-toy)` | admitted with `:verify-guards nil`; guards not verified |

Its translator rejects three more, recorded as submitted events with
their outcomes:

| Definition | Misuse |
| --- | --- |
| `SIL-TOY-LOSE` | an updated stobj passed where the stobj variable is required |
| `SIL-TOY-FAKE` | an ordinary list bound to the stobj name |
| `SIL-TOY-WRAP` | a stobj returned inside `cons` |

The export records each definition's stobj signatures, guard,
translated body and symbol class, and the callee guards.

The fixture is pinned by SHA-256
`87e86f59baf9c9f75d0a6773ebcf224a77a5217d87c785625e475d8d36471b94`.

## How the Lean source is generated

The checker generates `Translated/StobjFlow/Upstream/Source.lean`.
ACL2 produced no translation for the three rejected events. For
those, the generator translates the submitted source itself: its only
macro is a one-binding `LET` over its own variable, which it turns
into a lambda.

## What the Lean side proves

The Lean flow check and contract live in `Translated/StobjFlow`. On
these samples, `Upstream.Thms` proves:

- `bump_contract` and `rebind_contract`: guarded execution from a
  recognized stobj succeeds, agrees with total evaluation, and returns
  a recognized stobj with the expected data;
- `offGuard_rejected`: guarded execution of `SIL-TOY-NIL` stops at the
  guard, and total evaluation would return an unrecognized object;
- `misuses_rejected`: the flow check rejects the three events ACL2
  rejected.

### Model assumptions

`tableLaw`: an `UPDATE-TOY-SCALAR` call whose guard holds returns a
recognized stobj. It is proved from the existing `writeScalar_preserves`.

### Checked against ACL2

- The flow table is ACL2's `stobjs-in` and `stobjs-out` (`flow_table`).
- The guard table is ACL2's exported guards (`guard_table`).
- The interpreted functions are the toy DEFSTOBJ's checked logical
  bodies (`stobj_functions`).

### Supplied, not validated here

- `INTEGERP` and `ACL2-NUMBERP`.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_stobj_flow.py "$work/acl2" "$work/stobj-flow.json"
cmp "$work/stobj-flow.json" corpus/acl2/stobj-flow-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_stobj_flow.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream.Tests
```

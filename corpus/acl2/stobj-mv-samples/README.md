# ACL2 8.7 multiple values carrying the SIL-TOY stobj

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/stobj-mv-samples.lsp` reuses the existing `SIL-TOY`
`defstobj` and admits two definitions that return `(mv datum sil-toy)`:

- `SIL-TOY-PEEK-BUMP` returns the old scalar and the stobj with its
  scalar incremented.
- `SIL-TOY-RESET` returns `(mv 'nil sil-toy)`, or `(mv 't sil-toy)`
  after resetting the scalar.

ACL2 requires each stobj argument of `mv` to be the stobj variable
itself, so the updates are `let`-bound.

Its translator rejects three more, recorded with their outcomes:

| Definition | Misuse |
| --- | --- |
| `SIL-TOY-TWICE` | `(mv sil-toy sil-toy)` returns the stobj twice |
| `SIL-TOY-MIXED` | the stobj is in different positions in the two `IF` branches |
| `SIL-TOY-LISTED` | `(mv (cons sil-toy 'nil) sil-toy)` puts the stobj inside a `cons` |

The export records each definition's stobj signatures (`stobjs-out` is
`(NIL SIL-TOY)`), guard, translated body and symbol class.

The fixture is pinned by SHA-256
`63e275e5efd0d22a8224779efea733906a859245ca0928dcdc85b3c30c2a2395`.

## How the Lean source is generated

ACL2 translates `mv` to its logical representation, the proper list
`(cons datum (cons sil-toy 'nil))`, which the Lean side checks
directly.

`check_stobj_mv.py` checks the pin and that the stobj functions are
identical to the pinned toy `defstobj` export. It then generates
`Translated/StobjFlow/Mv/Upstream/Source.lean`. For the three rejected
events, which have no ACL2 translation, the generator translates `mv` to
that same list form.

## What the Lean side proves

The proofs live in `Translated/StobjFlow/Mv`. `flowMv` checks every
return of a term against an output signature. `mv_contract` proves that,
with guard obligations satisfied, guarded execution returns the total
value. That value is a proper list of the declared length, with a
recognized stobj in each stobj position, so ACL2's `(mv-nth i v)` at
that position is recognized.

For the samples:

- the two admitted definitions satisfy the contract;
- the three rejected events match none of the four two-value signatures;
- an admitted body fails against the swapped signature.

This is a restricted check, not ACL2's full single-threadedness:

- returns of a single stobj only;
- no `mv-let` of a callee's multiple values;
- no stobj in variables holding multiple values;
- no `state`.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_stobj_mv.py "$work/acl2" "$work/stobj-mv.json"
cmp "$work/stobj-mv.json" corpus/acl2/stobj-mv-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_stobj_mv.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Tests
```

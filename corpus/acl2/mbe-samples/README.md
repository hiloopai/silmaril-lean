# ACL2 8.7 `mbe` in tiny synthetic definitions

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver with the
certified `std/util/bstar` book.

## The definitions

ACL2 translates `(mbe :logic L :exec E)` to
`(return-last 'mbe1-raw E L)`. `tests/logic/acl2/mbe-samples.lsp`
admits four definitions:

| Definition | `:exec` | `:logic` | Guard | ACL2 status |
| --- | --- | --- | --- | --- |
| `SILMARIL-MBE-CAR` | `(car x)` | `(if (consp x) (car x) 'nil)` | `x` is a cons or `nil` | verified |
| `SILMARIL-MBE-FIX` | `x` | `(ifix x)` | `(integerp x)` | verified |
| `SILMARIL-MBE-LOGIC` | `(if (consp x) (car x) 'nil)` | `(car x)` | `t` | verified |
| `SILMARIL-MBE-BAD` | `(binary-+ x '2)` | `(binary-+ x '1)` | `(acl2-numberp x)` | not verified (`:verify-guards nil`) |

`SILMARIL-MBE-FIX` shows an equality that needs the guard.
`SILMARIL-MBE-LOGIC` has an unguarded `:logic` `car` that ACL2 never
executes. In `SILMARIL-MBE-BAD` the two branches differ.

## The export

`tests/logic/acl2/mbe-world.lsp` records, for each definition:

- the guard;
- the translated body and its `remove-guard-holders` form (the `:logic` code);
- the symbol class;
- the clauses of ACL2's guard conjecture (`:limited`).

It also records the guards of every callee, and the logical
definitions of `RETURN-LAST` and `IFIX`. The fixture is pinned by
SHA-256 `3945e64d25507a255909345d1bbbd0c662f2436953d363b00e598e8ad3e487e3`,
and `tests/logic/acl2/check_mbe.py` generates
`Translated/Mbe/Upstream/Source.lean`.

ACL2's exported guard of `RETURN-LAST` is
`(if (equal fn 'mbe1-raw) (equal last-arg eager-arg) 't)`. ACL2's guard
conjecture for `SILMARIL-MBE-LOGIC` contains only that equality, with no
guard of the `:logic` `car`.

## What the Lean side proves

`Translated/Mbe` executes only the `:exec` code of an `mbe`. It checks
the `:exec` guard obligations and, separately, the equality of the two
branches at each `mbe` that execution reaches.

- `execute_sound`: under the logical reading of `RETURN-LAST`, both
  conditions give execution the total value, which is the `:logic`
  value.
- For `SILMARIL-MBE-LOGIC`, the generic layer from #7899, which runs
  both branches, rejects the definition, while this layer verifies it.
- `acl2_agreement`: on all four definitions, the Lean outcome matches
  ACL2's status and holds exactly when ACL2's clauses hold.

## Supplied and checked meanings

Checked against ACL2's export:

- `RETURN-LAST` returns its last argument, as its exported definition
  `LAST-ARG` says.
- At an `mbe`, its exported guard is exactly the branch equality.
- `IFIX` matches its exported definition, given the supplied
  `INTEGERP`.

Supplied from the standard-object library and not independently
validated here: `CAR`, `CONSP`, `INTEGERP`, `ACL2-NUMBERP` and `NOT`.

This covers these four definitions only. It is not ACL2's macro
expansion of `mbe`, `verify-guards`, or guard or admission checking of
general sources.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_mbe.py "$work/acl2" "$work/mbe.json"
cmp "$work/mbe.json" corpus/acl2/mbe-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_mbe.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Tests
```

# ACL2 8.7 guards of tiny synthetic definitions

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
The run used the existing `export_bit_selection.export` driver, which
checks the certificate of the included `std/util/bstar` book.

## The definitions

`tests/logic/acl2/guard-samples.lsp` admits five definitions:

| Definition | Body | Guard | ACL2 status |
| --- | --- | --- | --- |
| `SILMARIL-GUARD-ADD` | `(binary-+ x y)` | both arguments are numbers | verified |
| `SILMARIL-GUARD-COND` | `(binary-+ x '1)` inside an `(acl2-numberp x)` test | `t` | verified |
| `SILMARIL-GUARD-LET` | a `b*` binding `z` to `(binary-+ x '1)`, then `(binary-+ z z)` | `(acl2-numberp x)` | verified |
| `SILMARIL-GUARD-LIST` | `(car x)` inside a `(consp x)` test | `t` | verified |
| `SILMARIL-GUARD-BAD` | `(binary-+ x '1)` | `t` | not verified (`:verify-guards nil`) |

## The export

`tests/logic/acl2/guard-world.lsp` records, for each definition:

- the formals;
- the guard and the translated body;
- the symbol class: `:COMMON-LISP-COMPLIANT` when ACL2 verified the guards, `:IDEAL` when it did not;
- the clauses of ACL2's guard conjecture (`guard-obligation`, `:limited`).

It also records ACL2's guards for `BINARY-+`, `CONS`, `EQUAL`,
`ACL2-NUMBERP`, `CONSP`, `CAR` and `NOT`.

The fixture is pinned by SHA-256
`42ab2649998d68253737b2d1455c86f6a1e38146b32ceb7e6d04e1843ee19a32`.
`tests/logic/acl2/check_guards.py` checks the pin and generates
`Translated/Guards/Upstream/Source.lean`.

## What the Lean side proves

The Lean layer lives in `Translated/Guards`.

- `guarded_of_obligation`: satisfied obligations make guarded
  execution succeed with the total value.
- `Upstream.Thms`, for the five definitions:
  - It proves `Verified` for the four that ACL2 verified, and refutes
    it for `SILMARIL-GUARD-BAD`. Guarded execution of that body stops at
    `x = NIL`, while total evaluation does not.
  - It proves that each outcome matches ACL2's recorded status, and that
    `Verified` holds exactly when ACL2's guard-conjecture clauses hold.

The callee guards are a supplied `GuardTable`. For `BINARY-+` and
`CAR`, the supplied predicate is proved equivalent to evaluating ACL2's
exported guard term. That equivalence uses the supplied standard-object
meanings of `ACL2-NUMBERP`, `CONSP` and `NOT`, which are not
independently validated here. The other callees' exported guards are
`'T`.

This covers these five definitions only. It does not implement ACL2's
`verify-guards`, guard simplification, tameness, `mbe`, or guards of
recursive or stobj definitions.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`. Then run:

```sh
python3 -B tests/logic/acl2/export_guards.py "$work/acl2" "$work/guards.json"
cmp "$work/guards.json" corpus/acl2/guard-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_guards.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.Guards.Upstream.Tests
```

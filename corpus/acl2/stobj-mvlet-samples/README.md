# ACL2 8.7 `mv-let` caller of a multiple-value SIL-TOY function

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/stobj-mvlet-samples.lsp` reuses the existing `SIL-TOY`
`defstobj` and the callee `SIL-TOY-PEEK-BUMP` from
`tests/logic/acl2/stobj-mv-samples.lsp`. The callee returns
`(mv old-scalar sil-toy)`, and its `stobjs-out` is `(NIL SIL-TOY)`.

The samples admit one caller, `SIL-TOY-PEEK-RESTORE`:

```lisp
(mv-let (old sil-toy) (sil-toy-peek-bump sil-toy)
  (let ((sil-toy (update-toy-scalar old sil-toy)))
    sil-toy))
```

ACL2 translates it to

```lisp
((lambda (mv)
   ((lambda (old sil-toy) ((lambda (sil-toy) sil-toy) (update-toy-scalar old sil-toy)))
    (mv-nth '0 mv) (mv-nth '1 mv)))
 (sil-toy-peek-bump sil-toy))
```

Its `stobjs-out` is `(SIL-TOY)` and its symbol class is
`:common-lisp-compliant`.

ACL2's translator rejects three more callers, each with a closed body, and
the export records their outcomes:

| Definition | Misuse | ACL2's error |
| --- | --- | --- |
| `SIL-TOY-KEEP` | `(mv-let (old new) ... (cons old new))` | the bound variable list is not compatible with `(NIL SIL-TOY)` |
| `SIL-TOY-DROP` | `(mv-let (old sil-toy) ... (binary-+ old (toy-scalar sil-toy)))` | SIL-TOY is bound in an `mv-let` but is not among its outputs |
| `SIL-TOY-WHOLE` | `(let ((both (sil-toy-peek-bump sil-toy))) both)` | a result of shape `(MV * SIL-TOY)` where `*` is required |

The export also records ACL2's guard of `MV-NTH`,
`(if (integerp n) (not (< n '0)) 'nil)`.

The fixture is pinned by SHA-256
`33b26461d3b826f5f254777548e5f8ac5fbed8e47afdb163b9af4c920977dfb6`.

## How the Lean source is generated

`check_stobj_mvlet.py` checks the pin, then checks two things against
earlier pinned exports:

- the stobj functions are identical to the pinned toy `defstobj` export;
- the `SIL-TOY-PEEK-BUMP` row is identical to the pinned stobj MV export.

It also checks that the admitted caller's translation is the closed
`mv-let` shape above. It then generates
`Translated/StobjFlow/MvLet/Upstream/Source.lean`.

The three rejected events have no ACL2 translation. For them, the
generator renders the closed `let` or `mv-let` in that same shape.

## What the Lean side proves

The proofs live in `Translated/StobjFlow/MvLet`. `flowCaller` accepts
ACL2's translated `mv-let` of a declared multiple-value call when all of
the following hold:

- the callee's actuals pass the existing `flowArgs` check;
- the inner actuals are `(mv-nth 'j mv)` in order;
- each stobj position binds that stobj's own name, and each ordinary
  position binds a non-stobj name;
- the body passes the existing single-value `flow` check and returns every
  stobj it bound;
- multiple-value functions appear nowhere else.

`flowCaller` also accepts a single-value body with no multiple-value call.

`caller_contract` proves that, with guard obligations satisfied, guarded
execution returns the total value, and that this value is a recognized
stobj of the caller's kind.

It relies on two model laws besides the existing `TableLaw`:

- `MvTableLaw`: a declared multiple-value function called within its guard
  on recognized stobjs returns a value matching its declared `stobjs-out`.
- `NthLaw`: the function checked as `mv-nth` is ACL2's logical
  `Object.mvNth`.

For the samples, SIL-TOY-PEEK-BUMP is interpreted by evaluating its
already-checked body from `Mv.Upstream`. `MvTableLaw` is therefore
`Mv.Upstream.peekBump_contract`. MV-NTH is the `Standard.Pure` binding.
The MV-NTH guard is supplied as "a nonnegative integer index", which is
how ACL2's exported guard reads; the signature has no `<` for checking
that exported guard term directly.

The results for the samples:

- `SIL-TOY-PEEK-RESTORE` passes the check with kind SIL-TOY, matching its
  `stobjs-out`, and its guards are verified.
- From a recognized SIL-TOY, guarded execution succeeds and returns a
  recognized SIL-TOY. That result is the original stobj, because the
  restore undoes the bump.
- Each rejected event is rejected for its own reason:
  - `SIL-TOY-KEEP` fails `bindsOuts`;
  - `SIL-TOY-DROP` fails `returnsBound`;
  - `SIL-TOY-WHOLE` passes plain `flow` but fails `singleValued`.

This is a restricted check, not ACL2's full single-threadedness:

- only one top-level, closed `mv-let`;
- no free variables passed through its lambdas;
- no nested `mv-let`;
- no `state`.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_stobj_mvlet.py "$work/acl2" "$work/stobj-mvlet.json"
cmp "$work/stobj-mvlet.json" corpus/acl2/stobj-mvlet-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_stobj_mvlet.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Tests
```

# ACL2 8.7 translations of tiny b* definitions

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.

The export ran in four steps:

1. Include the certified `std/util/bstar` book (SHA-256
   `dde9a791…`). The certificate is checked to have no skipped
   proofs, axioms or trust tags.
2. Admit the three synthetic definitions in
   `tests/logic/acl2/bstar-samples.lsp`. Their leaves are written in
   translated function syntax, so `b*` is the only macro:
   - `SILMARIL-BSTAR-BIND`, with two simple binders;
   - `SILMARIL-BSTAR-WHEN`, with a binder, a `(when (equal y 'nil))`
     early return and another binder;
   - `SILMARIL-BSTAR-SHADOW`, which rebinds its formal twice.
3. Record, for each definition, ACL2's arity, its formals, the
   submitted event (`get-event`) and the `unnormalized-body`
   translated by ACL2, all unchanged.
4. Evaluate the admitted definitions on five inputs in ACL2, with
   guard checking off.

The fixture is pinned by SHA-256
`1d2b57739dd8491da4c5733f09ec35ebddd49be7fdee44111868fa252a09e0c0`,
and a second export was byte-identical.

## Lean verification

This step runs no ACL2.

`tests/logic/acl2/check_bstar.py` checks the pin, revision and
source hashes. It then generates
`Translated/BStar/Upstream/Source.lean` with three parts:

- ACL2's translated bodies, as `Raw`;
- the submitted `b*` forms, as `BStar.Form`. Each leaf must occur
  verbatim in ACL2's translation, and any other binder kind is
  rejected;
- ACL2's observations.

`Upstream.Thms` proves by `rfl`, for every signature, interpretation
and named environment, that each translated body evaluates as the
fragment's meaning of its submitted form. With `elaborate_eval` from
#7806, each translated body therefore evaluates the same as the
fragment's elaboration. `Upstream.Tests` reproduces all five ACL2
observations by evaluating the exported bodies.

These results concern three definitions. They are not a general
correspondence for the `b*` macro. Guards, `define`, other binder
kinds and ACL2 admission are not modeled; ACL2 admitted the
definitions itself.

## Reproduce

```sh
work=$(mktemp -d)
git clone --depth 1 --branch 8.7 https://github.com/acl2/acl2.git "$work/acl2"
make -C "$work/acl2" LISP=sbcl
(cd "$work/acl2/books" && ACL2_CUSTOMIZATION=NONE ./build/cert.pl \
   --acl2 "$work/acl2/saved_acl2" --acl2-books "$work/acl2/books" std/util/bstar)
python3 -B tests/logic/acl2/export_bstar.py "$work/acl2" "$work/bstar.json"
cmp "$work/bstar.json" corpus/acl2/bstar-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_bstar.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.BStar.Upstream.Tests
```

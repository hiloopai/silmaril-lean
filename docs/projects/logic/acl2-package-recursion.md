# Recursive admission from ACL2 package source

[PackageRecursive](../../../Silmaril/ProofFormats/ACL2/Packages/Recursive/Thms.lean)
uses the same one-definition reader and lexical checks as the
[nonrecursive package adapter](acl2-packages.md). It reads the book header
in ACL2, resolves the definition in the selected package, and checks name
freshness against the supplied function and theorem tables. The singleton
recursive block uses the resulting home name and the full ordered formal
list. A self call must resolve to that name and use the declared arity.
Tests, recursive-call arguments, and old-world subterms use the prior
signature and the same finite lexical slots as the ordinary term reader.

`PackageRecursive.admit` takes a zero-based measured formal and a supplied
`Recursive.Certificate`. The existing checker verifies the certificate
against the actual lowered body and each call's path. `Admitted.terminates`
turns checked CDR descent into termination under ACL2 `O<` on finite
ordinals, given a lawful CDR size for the model's carrier. The standard object
instance uses `Object.acl2Count`. The resulting certificate, block, and
termination proof work with the existing recursive model and equation
operations. [Recursive checker](acl2-recursive-admission.md)

A following consumer book can call the admitted definition through a
checked package-aware include. [Two-book replay](acl2-package-replay.md)

This profile supports bare singleton `defun` sources, the package reader's
literal imports and lexical symbol subset, and recursive results in `IF`
branches and `CONS` operands. Old-world terms use the nonrecursive term
subset. Mutual recursion, recursive calls in branch tests or in call
arguments, other recursive result contexts, explicit measure declarations
and general ordinal certificates are outside the profile. Macro expansion,
reader dispatch, computed imports, native guard checking and book dependency
admission remain outside this source adapter.

## Pinned fixture

`SILMARIL-RECURSIVE::|copySpine|` uses imported Common Lisp primitives and
calls itself with both qualified and unqualified spellings. The Lean
regression reads the authored source and supplies a CDR certificate for
slot zero. Both calls are guarded by the outer positive `CONSP` test,
one test out from the innermost branch. The regression elaborates the
same resolved source as an ordinary core term in the extended signature
and proves that it equals the recursive block's equation body. It then
proves pointwise agreement with the admitted interpretation for every
standard-object valuation. Changed import homes, self-call homes, arity,
a qualified formal reference, a nondecreasing argument, the measure slot, and the
certificate path are covered by rejection tests.
[Lean proof and regressions](../../../tests/acl2/CheckPackageRecursion.lean)

Stock ACL2 independently certifies the same book, includes it in a fresh
process and checks its home names, formals and translated body. ACL2's
recorded justification uses `(ACL2-COUNT XS)`, `O-P` and `O<`. The native
checks also evaluate both modes on an improper list. The source-only
replay can emit guard and compiled-file warnings. Lean's supplied
certificate checks the actual lowered calls independently.
[Hash-pinned inputs](../../../tests/acl2/package-recursive/SHA256SUMS) ·
[Native assertions](../../../tests/acl2/package-recursive/observe.lsp)

```sh
make acl2-package-recursive-source-check
make check CHECK_TARGETS='+Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms'

work=$(mktemp -d)
git clone --depth 1 --branch 8.7 https://github.com/acl2/acl2.git "$work/acl2"
test "$(git -C "$work/acl2" rev-parse HEAD)" = bc6f4f49e81a0711214a8d91f0d06e0e084d2204
make -C "$work/acl2" LISP=sbcl
tests/acl2/package-recursive/check-native.sh "$work/acl2" "$work/results"
```

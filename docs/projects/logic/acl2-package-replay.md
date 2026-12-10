# ACL2 package-aware two-book replay

[`PackageReplay`](../../../Silmaril/ProofFormats/ACL2/Packages/Replay/Thms.lean)
uses the shared package setup and the [recursive source adapter](acl2-package-recursion.md)
to admit one producer at a caller-supplied sibling basename. The producer
world contains the block checked against the supplied CDR certificate. The
consumer must contain a package header, one literal `ACL2::INCLUDE-BOOK`,
and a bare nonrecursive definition whose body directly calls the producer.
The reader resolves the include head and the call in the consumer package.
It checks the exact basename, the producer's canonical home and arity, and
the lexical scope of the actual arguments.

`Replay.book` is a checked book over the producer world.
`Replay.extension` composes the recursive world extension with that book's
extension. The consumer equation records the specific producer call.
Given a model of the initial world and a lawful CDR size, `Replay.expand`
provides a model of both books whose reduct is the producer's well-founded
interpretation. Lean checks the supplied source and termination witness.
The basename is a logical input binding that source to one supported
include path. Filesystem lookup, search paths, include options, additional
dependencies, package setup inside books, and native certificate parsing
are outside this replay profile.

## Pinned ACL2 observations

The fixtures reuse `SILMARIL-RECURSIVE::|copySpine|` from the recursive
source check. A separate `SILMARIL-REPLAY` consumer imports the genuine
`ACL2::INCLUDE-BOOK` and the producer's symbol. Lean proves its wrapper
forwards every valuation in a model of both books. It runs two evaluations
on an improper list and rejects missing or changed includes, include
options or a wrong include head, a wrong callee home (even when the
foreign name is declared at the same arity), a wrong call arity, and a
bad CDR certificate. [Lean proof and cases](../../../Silmaril/ProofFormats/ACL2/Packages/Replay/Tests.lean)

The native script checks the fixture inputs against their committed hashes,
certifies both books in fresh ACL2 8.7 sessions, and includes only the
consumer in another fresh session. The assertions check the imported home
names, resolved consumer body, producer formals, and the same two values
as Lean. The script records hashes of that run's two generated certificates
and verifies both before replay. Negative cases remove either certificate
or substitute the consumer certificate for the producer's. These cases
fail before native inclusion. The hash check covers integrity against the
fresh run's outputs. ACL2 itself handles native certification and
inclusion, and the observations are evidence for the fixture.
[Fixture inputs](../../../scripts/acl2-package-replay/SHA256SUMS) ·
[Native assertions](../../../scripts/acl2-package-replay/observe.lsp)

```sh
lake build --wfail +Silmaril.ProofFormats.ACL2.Packages.Replay.Tests
make check CHECK_TARGETS='+Silmaril.ProofFormats.ACL2.Packages.Replay.Tests +Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms'
scripts/acl2-package-replay/check-native.sh /path/to/acl2 /path/to/new-results
```

Build stock ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` using
`make LISP=sbcl` in its checkout. Source-only certification can emit guard
and compiled-file warnings. The replay rejects uncertified-book warnings.

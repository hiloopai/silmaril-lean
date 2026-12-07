# Merkle Tree Certificates: the subtree core

`Silmaril.Formats.Mtc.Thms` specifies the Merkle-tree part of
[draft-davidben-tls-merkle-tree-certs-06](https://www.ietf.org/archive/id/draft-davidben-tls-merkle-tree-certs-06.html)
(§4 Subtrees, §5.4.1 cosignature input) over the Merkle Tree of
[RFC 9162 §2.1](https://www.rfc-editor.org/rfc/rfc9162#section-2.1).

- **Hashes.** `MTH({}) = HASH()`, `MTH({d}) = HASH(0x00 || d)` and
  `MTH(D_n) = HASH(0x01 || MTH(D[0:k]) || MTH(D[k:n]))`, with `k` the largest power of two
  below `n`. Every definition and theorem takes the hash `H : HashFn` (32-byte digests) as a
  parameter; `sha256Hash` is `Silmaril.Crypto.SHA256.digest`. Draft-06 tree hashes carry no log
  ID, index or range. The log ID, `uint64` range and hash are bound by `MTCSubtreeSignatureInput`
  (`signatureInput`), which is injective and distinct from every tree-hash input.
- **Subtrees.** `Subtree.Valid` is §4.1; `IsFull` adds a power-of-two size. `subtreeHash` is
  `MTH(D[start:end])`.
- **Proofs.** `inclusionProof`/`verifyInclusion` (§4.2), `subtreeProof`/`verifySubtree`
  (a subtree is a node of a larger one), `subtreeConsistencyProof`/`verifySubtreeConsistency`
  (§4.3) and `consistencyProof`/`verifyConsistency` (tree heads). Proofs are in the draft's
  order, deepest sibling first.
- **Theorems.** Each verifier is complete for honest proofs. Its soundness theorem concludes
  that the claim holds or `HashCollision H`, with no assumption on `H`.
  `verifyInclusion_compose` and `verifySubtree_trans` show that coalescing preserves proofs: a leaf
  proof into a subtree, followed by the proof of that subtree in a larger one, verifies against
  the larger one. `verifyConsistency_prefix` states append-only consistency between two logs.
  Accepted inclusion proofs for one position all have the same length, so truncated proofs and
  proofs with trailing hashes are rejected.

The verifiers are recursive. Their agreement with the bit-level loops of RFC 9162 §2.1.3.2 and
draft §4.3.2 is tested, not proved, by `scripts/mtc/reference.py selftest`. That script is a
Python transcription of the draft. `upstream` checks it against the accumulated vectors of the
draft's reference implementation
([davidben/merkle-tree-certs@c2e3302](https://github.com/davidben/merkle-tree-certs/blob/c2e3302062f115ff3e3bef3024f9ae6f4677acf4/demo/vectors_test.go)).
`write` generates `Silmaril.Formats.Mtc.Vectors`, whose SHA-256 examples the kernel checks.

```sh
lake build --wfail +Silmaril.Formats.Mtc.Thms +Silmaril.Formats.Mtc.Vectors
python3 -I scripts/mtc/reference.py check
python3 -I scripts/mtc/reference.py upstream
python3 -I scripts/mtc/reference.py selftest
```

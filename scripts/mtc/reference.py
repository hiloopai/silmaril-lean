#!/usr/bin/env python3
"""Reference for `Silmaril.Formats.Mtc`: draft-davidben-tls-merkle-tree-certs-06 §4 in Python.

    python3 -I scripts/mtc/reference.py write     # (re)write Silmaril/Formats/Mtc/Vectors.lean
    python3 -I scripts/mtc/reference.py check     # Vectors.lean matches the generator
    python3 -I scripts/mtc/reference.py upstream  # agree with the upstream accumulated vectors
    python3 -I scripts/mtc/reference.py selftest  # the recursive verifiers agree with the draft's loops

The tree hash, `PATH` and its verifier follow RFC 9162 §2.1 with HASH = SHA-256;
`SUBTREE_PROOF` and its verifier follow draft-06 §4.3.1 and §4.3.2 line by line. `climb` and
`reconstruct` transcribe the Lean verifiers of `Silmaril/Formats/Mtc/Defs.lean`; `selftest`
compares them with the draft's bit-level loops on honest, truncated, extended, mutated and
misplaced proofs.

`upstream` reproduces the accumulated SHA-256 test vectors of the draft's reference
implementation, https://github.com/davidben/merkle-tree-certs at
c2e3302062f115ff3e3bef3024f9ae6f4677acf4, `demo/vectors_test.go` (entries `d[i] = [i]`,
`i < 130`). That revision targets a later draft which also admits empty subtrees `[s, s)`; the
tree hashes and proofs of nonempty subtrees are unchanged from draft-06, so `upstream`
enumerates the empty ones as well.
"""

import hashlib
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
VECTORS = ROOT / "Silmaril/Formats/Mtc/Vectors.lean"


def sha256(data):
    return hashlib.sha256(bytes(data)).digest()


def hash_empty():
    return sha256(b"")


def hash_leaf(entry):
    return sha256(b"\x00" + bytes(entry))


def hash_node(left, right):
    return sha256(b"\x01" + left + right)


def split(n):
    """The largest power of two smaller than n, for n >= 2."""
    k = 1
    while k * 2 < n:
        k *= 2
    return k


def mth(entries):
    if not entries:
        return hash_empty()
    if len(entries) == 1:
        return hash_leaf(entries[0])
    k = split(len(entries))
    return hash_node(mth(entries[:k]), mth(entries[k:]))


def valid_subtree(start, end):
    """Draft-06 §4.1 (without end <= n)."""
    if not 0 <= start < end:
        return False
    k = 1
    while k < end - start:
        k *= 2
    return start % k == 0


def path(m, entries):
    """RFC 9162 §2.1.3.1 PATH(m, D_n)."""
    n = len(entries)
    if n == 1:
        return []
    k = split(n)
    if m < k:
        return path(m, entries[:k]) + [mth(entries[k:])]
    return path(m - k, entries[k:]) + [mth(entries[:k])]


def verify_inclusion(leaf_index, tree_size, leaf_hash, proof, root):
    """RFC 9162 §2.1.3.2."""
    if leaf_index >= tree_size:
        return False
    fn, sn, r = leaf_index, tree_size - 1, leaf_hash
    for p in proof:
        if sn == 0:
            return False
        if fn & 1 or fn == sn:
            r = hash_node(p, r)
            while not fn & 1 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = hash_node(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


def subtree_subproof(start, end, entries, known):
    """Draft-06 §4.3.1 SUBTREE_SUBPROOF."""
    n = len(entries)
    if start == 0 and end == n:
        return [] if known else [mth(entries)]
    k = split(n)
    if end <= k:
        return subtree_subproof(start, end, entries[:k], known) + [mth(entries[k:])]
    if k <= start:
        return subtree_subproof(start - k, end - k, entries[k:], known) + [mth(entries[:k])]
    assert start == 0
    return subtree_subproof(0, end - k, entries[k:], False) + [mth(entries[:k])]


def subtree_proof(start, end, entries):
    return subtree_subproof(start, end, entries, True)


def verify_subtree_consistency(n, start, end, proof, node_hash, root_hash):
    """Draft-06 §4.3.2."""
    if not (valid_subtree(start, end) and end <= n):
        return False
    proof = list(proof)
    if end == n:
        fn, sn, r = start, end - 1, node_hash
        while not fn & 1 and sn != 0:
            fn >>= 1
            sn >>= 1
        for p in proof:
            if sn == 0:
                return False
            r = hash_node(p, r)
            while not sn & 1 and sn != 0:
                sn >>= 1
            sn >>= 1
        return sn == 0 and r == root_hash
    if not proof:
        return False
    if (end - start) & (end - start - 1) == 0:
        proof = [node_hash] + proof
    fn, sn, tn = start, end - 1, n - 1
    while sn & 1 and fn != sn:
        fn >>= 1
        sn >>= 1
        tn >>= 1
    fr = sr = proof[0]
    for c in proof[1:]:
        if tn == 0:
            return False
        if sn & 1 or sn == tn:
            if fn < sn:
                fr = hash_node(c, fr)
            sr = hash_node(c, sr)
            while not sn & 1 and sn != 0:
                fn >>= 1
                sn >>= 1
                tn >>= 1
        else:
            sr = hash_node(sr, c)
        fn >>= 1
        sn >>= 1
        tn >>= 1
    return tn == 0 and fr == node_hash and sr == root_hash


# Transcriptions of the Lean verifiers (proofs read root first).

def climb(n, lo, hi, node, proof):
    if not proof:
        return node if (lo == 0 and hi == n) else None
    sibling, rest = proof[0], proof[1:]
    if n <= 1:
        return None
    k = split(n)
    if hi <= k:
        r = climb(k, lo, hi, node, rest)
        return None if r is None else hash_node(r, sibling)
    if k <= lo:
        r = climb(n - k, lo - k, hi - k, node, rest)
        return None if r is None else hash_node(sibling, r)
    return None


def reconstruct(n, lo, hi, known, node, proof):
    if not proof:
        return (node, node) if (known and lo == 0 and hi == n) else None
    c, rest = proof[0], proof[1:]
    if lo == 0 and hi == n:
        return (c, c) if (not known and not rest) else None
    if n <= 1:
        return None
    k = split(n)
    if hi <= k:
        r = reconstruct(k, lo, hi, known, node, rest)
        return None if r is None else (r[0], hash_node(r[1], c))
    if k <= lo:
        r = reconstruct(n - k, lo - k, hi - k, known, node, rest)
        return None if r is None else (r[0], hash_node(c, r[1]))
    if lo == 0:
        r = reconstruct(n - k, 0, hi - k, False, node, rest)
        return None if r is None else (hash_node(c, r[0]), hash_node(c, r[1]))
    return None


def lean_inclusion(start, end, index, entry, proof, root):
    if not (valid_subtree(start, end) and start <= index < end):
        return False
    return climb(end - start, index - start, index - start + 1, hash_leaf(entry), proof[::-1]) == root


def lean_consistency(n, start, end, proof, node, root):
    return (valid_subtree(start, end) and end <= n
            and reconstruct(n, start, end, True, node, proof[::-1]) == (node, root))


def entries(n):
    return [bytes([i]) for i in range(n)]


def selftest():
    data = entries(40)
    checked = 0
    for n in range(1, 34):
        root = mth(data[:n])
        for end in range(1, n + 1):
            for start in range(end):
                if not valid_subtree(start, end):
                    continue
                proof = subtree_proof(start, end, data[:n])
                node = mth(data[start:end])
                variants = [proof, proof + [node], proof[:-1], proof[1:], [node] + proof,
                            proof[::-1], []]
                for j in range(len(proof)):
                    mutated = list(proof)
                    mutated[j] = bytes(32)
                    variants.append(mutated)
                for s2, e2, n2 in [(start, end, n + 1), (start, end, max(end, n - 1)),
                                   (0, end, n), (start, min(end + 1, n), n)]:
                    if valid_subtree(s2, e2) and e2 <= n2:
                        variants.append(subtree_proof(s2, e2, data[:n2]))
                for q in variants:
                    for nh, rh in [(node, root), (bytes(32), root), (node, bytes(32))]:
                        assert verify_subtree_consistency(n, start, end, q, nh, rh) == \
                            lean_consistency(n, start, end, q, nh, rh), (n, start, end, q)
                        checked += 1
                    if end == start + 1:
                        assert verify_inclusion(start, n, hash_leaf(data[start]), q, root) == \
                            lean_inclusion(0, n, start, data[start], q, root), (n, start, q)
                        checked += 1
                if end == start + 1:
                    assert proof == path(start, data[:n])
    print(f"selftest: {checked} verifier decisions agree")


def upstream():
    def valid(s, e):
        return s == e or valid_subtree(s, e)
    data = entries(130)
    h = hashlib.sha256()
    for e in range(131):
        for s in range(e + 1):
            if valid(s, e):
                h.update(f"[{s}, {e}) {mth(data[s:e]).hex()}\n".encode())
    assert h.hexdigest() == "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81"
    h = hashlib.sha256()
    for e in range(131):
        for s in range(e + 1):
            if valid(s, e):
                for i in range(s, e):
                    proof = path(i - s, data[s:e])
                    h.update((f"{i} [{s}, {e})" + "".join(" " + x.hex() for x in proof) + "\n").encode())
    assert h.hexdigest() == "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f"
    h = hashlib.sha256()
    for n in range(131):
        for e in range(n + 1):
            for s in range(e + 1):
                if valid(s, e):
                    proof = [] if s == e else subtree_proof(s, e, data[:n])
                    h.update((f"[{s}, {e}) {n}" + "".join(" " + x.hex() for x in proof) + "\n").encode())
    assert h.hexdigest() == "10fa99b37bf9bf9ffa26b412fbd98bd75363256d0b75d61bc4538b9c9c5a0a74"
    print("upstream: subtree hash, inclusion and consistency vectors match")


# Vectors.lean

def lit(digest):
    return f"(hex 0x{digest.hex()})"


def lits(digests, indent="    "):
    if not digests:
        return "[]"
    return "[" + (",\n" + indent + " ").join(lit(d) for d in digests) + "]"


def generate():
    d = entries(16)
    o = []
    w = o.append
    w("module\n")
    w("public import Silmaril.Formats.Mtc.Defs\n")
    w("/-!")
    w("# Merkle Tree Certificates: known-answer checks\n")
    w("SHA-256 vectors for `draft-davidben-tls-merkle-tree-certs-06` over the entries `d[i] = [i]` of")
    w("the draft's reference implementation, checked by evaluation in the kernel. Generated by")
    w("`python3 -I scripts/mtc/reference.py write` from an independent Python transcription of")
    w("the draft, which `reference.py upstream` checks against the reference implementation's")
    w("accumulated vectors.")
    w("-/\n")
    w("namespace Silmaril.Formats.Mtc.Vectors\n")
    w("open Silmaril.Formats.Mtc\n")
    w("/-- The entries `d[0] = [0], …, d[n-1] = [n-1]`. -/")
    w("def entries (n : Nat) : List Bytes := (List.range n).map fun i => [UInt8.ofNat i]\n")
    w("/-- A digest written as one big-endian hexadecimal number. -/")
    w("def hex (value : Nat) : Digest := Digest.ofBytes (putLE 32 value).reverse\n")

    w("/-! ## Tree hashes -/\n")
    w(f"example : hashEmpty sha256Hash = {lit(hash_empty())} := by decide +kernel")
    for n in [1, 2, 3, 5, 7, 8]:
        w(f"example : mth sha256Hash (entries {n}) =\n    {lit(mth(d[:n]))} := by decide +kernel")
    w(f"example : subtreeHash sha256Hash (entries 8) ⟨4, 8⟩ =\n    {lit(mth(d[4:8]))} := by decide +kernel")
    w(f"example : subtreeHash sha256Hash (entries 8) ⟨4, 7⟩ =\n    {lit(mth(d[4:7]))} := by decide +kernel")
    w("-- [4, 7) is valid; [2, 5) and [1, 3) are not (§4.1).")
    w("example : (⟨4, 7⟩ : Subtree).Valid ∧ ¬ (⟨2, 5⟩ : Subtree).Valid ∧ ¬ (⟨1, 3⟩ : Subtree).Valid := by decide")
    w("example : (⟨4, 8⟩ : Subtree).IsFull ∧ ¬ (⟨4, 7⟩ : Subtree).IsFull := by decide")
    w("example : (⟨8, 13⟩ : Subtree).split = (⟨8, 12⟩, ⟨12, 13⟩) := by decide\n")

    w("/-! ## Inclusion proofs at the boundaries -/\n")
    cases = [(0, 7, 0), (0, 7, 6), (0, 8, 7), (0, 5, 4), (4, 8, 5), (4, 7, 6)]
    for s, e, i in cases:
        proof = path(i - s, d[s:e])
        root = mth(d[s:e])
        assert verify_inclusion(i - s, e - s, hash_leaf(d[i]), proof, root)
        w(f"example : inclusionProof sha256Hash (entries {e}) ⟨{s}, {e}⟩ {i} =\n    {lits(proof)} := by decide +kernel")
        w(f"example : verifyInclusion sha256Hash ⟨{s}, {e}⟩ {i} [{i}]\n    {lits(proof)} =\n"
          f"    some {lit(root)} := by decide +kernel")
    w("-- SUBTREE_PROOF(start, start + 1, D_n) = PATH(start, D_n) (§4.3.1).")
    w("example : subtreeConsistencyProof sha256Hash (entries 7) ⟨5, 6⟩ 7 =\n"
      "    inclusionProof sha256Hash (entries 7) ⟨0, 7⟩ 5 := by decide +kernel\n")

    w("/-! ## Coalescing a full subtree -/\n")
    for (s1, e1), (s2, e2) in [((0, 4), (0, 7)), ((0, 4), (0, 8)), ((4, 8), (0, 8))]:
        proof = subtree_proof(s1 - s2, e1 - s2, d[s2:e2])
        inner, outer = mth(d[s1:e1]), mth(d[s2:e2])
        assert lean_consistency(e2 - s2, s1 - s2, e1 - s2, proof, inner, outer)
        w(f"example : subtreeProof sha256Hash (entries {e2}) ⟨{s1}, {e1}⟩ ⟨{s2}, {e2}⟩ =\n    {lits(proof)} := by decide +kernel")
        w(f"example : verifySubtree sha256Hash ⟨{s1}, {e1}⟩ ⟨{s2}, {e2}⟩\n    {lit(inner)}\n"
          f"    {lits(proof)} =\n    some {lit(outer)} := by decide +kernel")
    leaf = path(1, d[4:8])
    up = subtree_proof(4, 8, d[:8])
    assert leaf + up == path(5, d[:8])
    w("-- Entry 5's proof into [4, 8), extended by the proof of [4, 8) in [0, 8), is its proof into [0, 8).")
    w(f"example : composeInclusion (inclusionProof sha256Hash (entries 8) ⟨4, 8⟩ 5)\n"
      f"    (subtreeProof sha256Hash (entries 8) ⟨4, 8⟩ ⟨0, 8⟩) =\n"
      f"    inclusionProof sha256Hash (entries 8) ⟨0, 8⟩ 5 := by decide +kernel\n")

    w("/-! ## Consistency proofs -/\n")
    proof = subtree_proof(0, 3, d[:7])
    assert lean_consistency(7, 0, 3, proof, mth(d[:3]), mth(d[:7]))
    w(f"example : consistencyProof sha256Hash (entries 7) 3 7 =\n    {lits(proof)} := by decide +kernel")
    w(f"example : verifyConsistency sha256Hash 3 7\n    {lit(mth(d[:3]))}\n    {lit(mth(d[:7]))}\n"
      f"    {lits(proof)} = true := by decide +kernel")
    proof6 = subtree_proof(0, 6, d[:7])
    w("-- [0, 6) straddles the split of 7: its hash is rebuilt from the proof.")
    w(f"example : consistencyProof sha256Hash (entries 7) 6 7 =\n    {lits(proof6)} := by decide +kernel")
    proof48 = subtree_proof(4, 8, d[:13])
    assert verify_subtree_consistency(13, 4, 8, proof48, mth(d[4:8]), mth(d[:13]))
    w(f"example : verifySubtreeConsistency sha256Hash ⟨4, 8⟩ 13\n    {lit(mth(d[4:8]))}\n    {lit(mth(d[:13]))}\n"
      f"    {lits(proof48)} = true := by decide +kernel\n")

    w("/-! ## Rejections -/\n")
    proof = path(6, d[:7])
    root = mth(d[:7])
    mutated = [bytes([proof[0][0] ^ 1]) + proof[0][1:]] + proof[1:]
    assert not verify_inclusion(6, 7, hash_leaf(d[6]), mutated, root)
    w("-- A mutated sibling yields another root.")
    w(f"example : verifyInclusion sha256Hash ⟨0, 7⟩ 6 [6]\n    {lits(mutated)} ≠\n    some {lit(root)} := by decide +kernel")
    w("-- The proof of entry 6, presented for entry 5, yields another root.")
    w(f"example : verifyInclusion sha256Hash ⟨0, 7⟩ 5 [6]\n    {lits(proof)} ≠\n    some {lit(root)} := by decide +kernel")
    w("-- A trailing sibling, a missing sibling, an out-of-range index and an invalid subtree.")
    w(f"example : verifyInclusion sha256Hash ⟨0, 7⟩ 6 [6]\n    {lits(proof + [root])} = none := by decide +kernel")
    w(f"example : verifyInclusion sha256Hash ⟨0, 7⟩ 6 [6]\n    {lits(proof[:-1])} = none := by decide +kernel")
    w(f"example : verifyInclusion sha256Hash ⟨0, 7⟩ 7 [7]\n    {lits(proof)} = none := by decide +kernel")
    w(f"example : verifyInclusion sha256Hash ⟨2, 5⟩ 3 [3] [] = none := by decide +kernel")
    w("-- [2, 4) is not a node of [0, 7) under these siblings, and [1, 3) is not a subtree.")
    up = subtree_proof(0, 4, d[:7])
    w(f"example : verifySubtree sha256Hash ⟨2, 4⟩ ⟨0, 7⟩\n    {lit(mth(d[2:4]))}\n    {lits(up)} = none := by decide +kernel")
    w(f"example : verifySubtree sha256Hash ⟨1, 3⟩ ⟨0, 7⟩\n    {lit(mth(d[1:3]))}\n    {lits(up)} = none := by decide +kernel")
    w("-- A consistency proof with a mutated hash, and one for the wrong old size.")
    cons = subtree_proof(0, 3, d[:7])
    bad = cons[:-1] + [bytes([cons[-1][0] ^ 1]) + cons[-1][1:]]
    assert not verify_subtree_consistency(7, 0, 3, bad, mth(d[:3]), mth(d[:7]))
    assert not verify_subtree_consistency(7, 0, 4, cons, mth(d[:4]), mth(d[:7]))
    w(f"example : verifyConsistency sha256Hash 3 7\n    {lit(mth(d[:3]))}\n    {lit(mth(d[:7]))}\n"
      f"    {lits(bad)} = false := by decide +kernel")
    w(f"example : verifyConsistency sha256Hash 4 7\n    {lit(mth(d[:4]))}\n    {lit(mth(d[:7]))}\n"
      f"    {lits(cons)} = false := by decide +kernel\n")

    w("/-! ## Bytes -/\n")
    w("example : putU64 0x0102030405060708 = [1, 2, 3, 4, 5, 6, 7, 8] := by decide")
    w("example : decodeHashes (List.replicate 64 0) = some [Digest.ofBytes [], Digest.ofBytes []] := by decide")
    w("example : decodeHashes (List.replicate 33 0) = none := by decide")
    label = b"mtc-subtree/v1\n\x00"
    w(f"example : subtreeLabel = {list(label)} := by decide")
    w("example : (signatureInput [7] ⟨[1, 2], 4, 8, Digest.ofBytes []⟩).take 32 =")
    sig = list(label) + [1, 7, 2, 1, 2] + [0] * 7 + [4] + [0] * 7 + [8] + [0] * 32
    w(f"    {sig[:32]} := by decide\n")
    w("end Silmaril.Formats.Mtc.Vectors")
    return "\n".join(o) + "\n"


def main():
    command = sys.argv[1] if len(sys.argv) > 1 else "check"
    if command == "write":
        VECTORS.write_text(generate())
    elif command == "check":
        if VECTORS.read_text() != generate():
            sys.exit(f"{VECTORS.relative_to(ROOT)} is stale: run reference.py write")
        print("check: Vectors.lean is up to date")
    elif command == "upstream":
        upstream()
    elif command == "selftest":
        selftest()
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()

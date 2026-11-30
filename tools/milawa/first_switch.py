"""Pin the reconstructed first-switch stream and stage the two-record control."""

from hashlib import sha256

CONTROL = {
    "commute-or-control.events": (
        b'(VERIFY COMMUTE-OR-CONTROL (POR* (PEQUAL* X X) (PEQUAL* Y Y)) '
        b'"Proofs/commute-or-control.proof")\n',
        "b3984a2110d40ad1cf89eb7e2d444e2b5c5fff818e556127440b49bba55df49d",
    ),
    "Proofs/commute-or-control.proof": (
        b"(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)) "
        b"((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))))\n",
        "4cb2ba8ce8d905f4b994a08f0b1708ad15e7d82f1532c7d8e704ce122f1f3154",
    ),
}


def check_digest(label, data, expected):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{label}: expected SHA-256 {expected}")


def stage_controls(directory, records):
    if len(records) != 4612:
        raise ValueError("expected the 4612 pinned event records")
    lines = [record for record, _ in records]
    check_digest("first-switch.events", b"".join(lines),
                 "e9ed27d7e230f2f77ab1df845dccef870ab7441aee53e2658ee1188d41887a47")
    check_digest("missing-fidelity.events", b"".join(lines[:-2] + lines[-1:]),
                 "9f028d03faff50122b94c4e1daac3c454e1eb3c45f9dca324a595652b3c7151a")
    for name, (data, digest) in CONTROL.items():
        check_digest(name, data, digest)
        (directory / name).write_bytes(data)

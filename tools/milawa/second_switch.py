"""Pin the #5891 second-switch streams and stage the exact reflexivity control."""

CONTROL = {
    "reflexivity-control.events": (
        b'(VERIFY REFLEXIVITY-CONTROL (PEQUAL* X X) "Proofs/reflexivity-control.proof")\n',
        "21a2d3a4a3dafefa23142a53628d14e89e8f5684db80c7c5fc890b76487851f6",
    ),
    "Proofs/reflexivity-control.proof": (
        b"(BUILD.REFLEXIVITY (PEQUAL* X X))\n",
        "30f1a6488d3e961ce38a1b4e286fe093860bbe2c4cbe4c41220d5bbb8b531ad4",
    ),
}


def stage_controls(directory, records, check_digest):
    if len(records) != 5658:
        raise ValueError("expected the 5658 pinned event records")
    lines = [record for record, _ in records]
    check_digest("through-level3.events", b"".join(lines),
                 "1a57eeae63ddbd12de28cc951d8f39112717114a2812e171b405acdb02717f29")
    check_digest("through-level3-missing-fidelity.events", b"".join(lines[:-2] + lines[-1:]),
                 "61f52bbe2a9ed3dbae0d4f710651a36858a2e8fc717ad1f86ed6ee2d77a280f5")
    for name, (data, digest) in CONTROL.items():
        check_digest(name, data, digest)
        (directory / name).write_bytes(data)

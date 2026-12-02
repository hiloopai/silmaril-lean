"""Reproduce PyArrow 26.0.1 typed BUFFER/LZ4_FRAME replacements and verify the feature control."""

import argparse
import hashlib
import runpy
import struct
from pathlib import Path

import pyarrow as pa

SCRIPTS = Path(__file__).resolve().parent
REPLACEMENT = runpy.run_path(str(SCRIPTS / "typed_zstd_replacements.py"))
LZ4 = runpy.run_path(str(SCRIPTS / "typed_lz4_deltas.py"))
FIXTURE = REPLACEMENT["FIXTURE"]
HERE = FIXTURE["HERE"]
PINS = {
    "mixed-dictionary-value-replacements-lz4.arrows": "dd2351d5be772bd98ec2c2353eca5209cda38488ce790662e3b4f55c25bae43c",
    "mixed-dictionary-value-replacements-lz4-advertised.arrows": "ddf5036797bcde4846815be71eff7d674d7b5542386601c8aa76863ee53226c6",
}


def generate():
    schema, snapshots, supplied = REPLACEMENT["case"]()
    coded, plain = LZ4["generate"](schema, snapshots, supplied)
    edited = FIXTURE["advertise_replacement_feature"](coded, (1, 2))
    size, = struct.unpack_from("<I", coded, 4)
    assert plain[:8 + size] == coded[:8 + size]
    assert edited[8 + size + 48:] == coded[8 + size:]
    return coded, edited, plain


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    parser.add_argument("--describe", action="store_true")
    args = parser.parse_args()
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    coded, edited, plain = generate()
    events, compressed, forms = LZ4["inspect_buffers"](coded, plain, args.describe)
    assert events == [
        (0, False), (1, False), "record", (0, False), "record", (1, False),
        "record", (0, True), "record", (0, False), "record",
    ]
    # Both typed shrinks and all five records contain a real compressed block.
    assert {2, 3, 4, 5, 6, 8, 10} <= compressed, compressed
    assert forms == {"empty", "stored", "compressed"}
    assert len(list(LZ4["FRAMES"](edited, feature=(1, 2), deltas=True, compression_type=0))) == len(events)
    reference_name = "mixed-dictionary-value-replacements-zstd-reference.arrows"
    assert plain == (HERE / reference_name).read_bytes()
    assert hashlib.sha256(plain).hexdigest() == REPLACEMENT["PINS"][reference_name]
    REPLACEMENT["compare_batches"](coded, edited, plain)
    REPLACEMENT["check_stale_control"](coded, edited, compression_type=0)

    for (name, pin), data in zip(PINS.items(), (coded, edited), strict=True):
        digest = hashlib.sha256(data).hexdigest()
        if args.regenerate:
            (HERE / name).write_bytes(data)
            print(f"{digest}  {name}")
        else:
            assert data == (HERE / name).read_bytes() and digest == pin, name
    print("PyArrow 26.0.1 verified compressed LZ4 in both typed shrinks, all records and the schema-only control")


if __name__ == "__main__":
    main()

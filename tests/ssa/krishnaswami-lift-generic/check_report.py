"""Check the generic part of a kernel comparison with Krishnaswami's ssa-v2."""

import argparse
from hashlib import sha256
from pathlib import Path

# SSA.Generic.Calculus.Conc at 2cf150eaba886f3be0bd3ebb420418dd3dac3aef.
# Sort the source module, line, name and need for a definition value (TSV with LF).
INVENTORY = "c67057e056abbb85dafa70a10e3930eb12d7efe8252ffbc9124c3cbc8b61c78d"
PREFIX = "SSA.Generic.Calculus.Conc."
VERSION = "SSA.V2cf150ea."
HEADER = "Silmaril.SSA.KrishnaswamiLift.Generic."
EQUAL = {"same", "defeq"}


def mapping():
    result = {}
    for line in Path(__file__).with_name("names.tsv").read_text(encoding="utf-8").splitlines():
        src, dst = line.split("\t")
        if src in result or not src.startswith("SSA.") or dst != VERSION + src[4:]:
            raise ValueError(f"Bad translation for {src}")
        result[src] = dst
    return result


def verify(report):
    names = mapping()
    found = set()
    owners = set()
    inventory = []
    bodies = 0
    with report.open(encoding="utf-8") as stream:
        for line in stream:
            if not line.startswith(PREFIX):
                continue
            mod, pos, src, owner, dst, ty, val = line.rstrip("\n").split("\t")
            if ty not in EQUAL or val not in EQUAL | {"-"}:
                raise ValueError(f"Comparison failed for {src} ({ty}, {val})")
            if dst in owners or not owner.startswith("Silmaril.SSA."):
                raise ValueError(f"Duplicate or hidden declaration {dst}")
            owners.add(dst)
            kind = "type" if val == "-" else "value"
            inventory.append("\t".join([mod, pos, src, kind]) + "\n")
            bodies += val != "-"
            key = src
            while key and key not in names:
                key = key.rpartition(".")[0]
            if key:
                expected = HEADER + mod[len(PREFIX):]
                if dst != names[key] + src[len(key):] or owner not in {
                    expected + ".Defs", expected + ".Thms"
                }:
                    raise ValueError(f"Wrong translation or header for {src}")
                found.add(src)
            elif dst.startswith(VERSION):
                raise ValueError(f"Missing translation for {src}")
    if sha256("".join(sorted(inventory)).encode()).hexdigest() != INVENTORY:
        raise ValueError("The source inventory changed or is incomplete")
    if len(found) != 255 or not names.keys() <= found:
        raise ValueError("The generic prefix table is incomplete or has unused entries")
    print(f"Checked {len(owners)} signatures and {bodies} definition values, "
          f"including {len(found)} versioned source names.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="Seven-column TSV from the kernel comparison")
    verify(parser.parse_args().report)

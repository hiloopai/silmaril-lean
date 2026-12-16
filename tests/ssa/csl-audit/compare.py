"""Compare the two Exports.lean inventories at the pinned source revision.

Run in the Silmaril root. Stdout is a TSV of source modules, names and
public target imports. Check on-demand elaborator auxiliaries in a fresh
client before writing the table.
"""

from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = "Silmaril.SSA.Krishnaswami"


@lru_cache(maxsize=None)
def exports(module):
    contents = Path(module.replace(".", "/") + ".lean").read_text()
    result = {module}
    for dep in re.findall(r"^public import (\S+)", contents, re.M):
        if dep.startswith(root + "."):
            result.update(exports(dep))
    return result


def inventory(path):
    return [line.split("\t") for line in Path(path).read_text().splitlines()]


def compare(source, target):
    # Anchor the complete module/name inventory, including repeated names.
    pairs = sorted(f"{mod}\t{name}\n" for mod, name in source)
    expected = "7055bfd95672f284f207d8d9417354c2613f970dd223fc835cee6e5901b00479"
    if sha256("".join(pairs).encode()).hexdigest() != expected:
        raise ValueError("Expected the 80df7ea inventory built with Lean 4.34.0")
    owners = defaultdict(set)
    for mod, name in target:
        owners[name].add(mod)
    headers = set()
    lazy = set()
    rows = set()
    for mod, name in source:
        header = root + mod.removeprefix("SSA") + ".Thms"
        headers.add(header)
        visible = exports(header)
        if not owners[name] & visible:
            # A generated equation or simp lemma can be recorded in the
            # first module that used it. Check visibility of the parent.
            parent, _, suffix = name.rpartition(".")
            if suffix not in ("eq_def", "congr_simp") or not owners[parent] & visible:
                raise ValueError(f"{name} is unavailable from {header}")
            if not re.fullmatch(r"[\w'.]+", name):
                raise ValueError(f"Unexpected auxiliary name: {name}")
            lazy.add(name)
        rows.add((mod, name, header))
    count = len({row[1] for row in rows})
    if count != 18116 or not headers <= exports(root + ".Thms"):
        raise ValueError("Wrong source inventory or incomplete target import")
    with tempfile.TemporaryDirectory() as tmp:
        client = Path(tmp) / "Generated.lean"
        client.write_text("module\nimport Silmaril.SSA.CSLAudit.Thms\n" +
                          "".join(f"#check {name}\n" for name in sorted(lazy)))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(client)],
                       stdout=subprocess.DEVNULL, check=True)
    print(f"{count} names, {len(lazy)} on-demand checks", file=sys.stderr)
    print("source_module", "name", "public_import", sep="\t")
    for row in sorted(rows):
        print(*row, sep="\t")


if __name__ == "__main__":
    compare(inventory(sys.argv[1]), inventory(sys.argv[2]))

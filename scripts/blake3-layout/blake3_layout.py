#!/usr/bin/env python3
"""Generate Lean modules that prove `file => BLAKE3 digest` for a file held as a page tree.

The file becomes a `PagedBytes (PackedLog h)`: its size and a left-balanced tree of physical
pages of 512, 1024 or 4096 bytes (`--page-size`). Modules follow the Lean HDD generator's
grouping (`tools/lean-hdd/geometry.py`): `Leaf_<index>` modules of `--leaf-bytes` and
`Tile_<level>_<index>` branch modules of up to `--fanout` children, under one root module.
`--leaf-bytes 32768 --fanout 4 --layout hierarchical` reproduces the SQLite HDD fixture's
modules; the defaults (131072, 16) were the fastest measured
(`docs/projects/formats/blake3-page-layouts.md`). The physical page, the 1024-byte BLAKE3 chunk, the
certificate batch and the module grouping are independent.

Proof modes (`--mode`):

* `staged`: each leaf module certifies its group's chaining value, by one wide batch when the
  group is full (`treeOutput_wide`/`halfOutput_wide`) and by direct kernel evaluation otherwise.
  Branch and root modules combine their children's certificates (`treeOutput_node`/
  `halfOutput_node`) and check only the parent compressions.
* `staged-serial`: the same modules, with every leaf group checked by direct evaluation
  (one `compress1024` per full chunk) instead of the wide batch.
* `direct`: leaf and branch modules hold only data; the root checks the whole digest in one
  kernel evaluation.

Every literal chaining value comes from `reference.py` and is re-checked by the kernel. The
pages are the only data read from the file; no chaining value is trusted.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "tools/lean-hdd"))

from geometry import Layout, Tile  # noqa: E402  (the HDD generator's grouping)
from reference import CHUNK, Tree, left_leaves  # noqa: E402

NAME = re.compile(r"[A-Z][A-Za-z0-9_]*")
PREFIX = "Generated.Blake3Layout"
MODES = ("staged", "staged-serial", "direct")


class Store:
    def __init__(self, data: bytes, out: Path, name: str, page_size: int, leaf_bytes: int,
                 fanout: int, mode: str, layout_mode: str, literal_bytes: int | None = None,
                 batch_bytes: int | None = None):
        self.data = data
        self.size = len(data)
        self.out = out
        self.name = name
        self.page = page_size
        self.log = page_size.bit_length() - 1
        self.mode = mode
        self.layout = Layout(self.size, page_size, leaf_bytes, fanout, layout_mode)
        self.tree = Tree(data)
        self.npages = self.layout.page_count
        self.registry: list[dict] = []
        self.half = page_size == 512
        self.g = {4096: 2, 1024: 0}.get(page_size)
        if not self.half and self.g is None:
            raise ValueError("page size must be 512, 1024 or 4096")
        self.root_module = f"{PREFIX}.{name}"
        self.certs: dict[tuple[int, int], str] = {}
        self.batch = min(batch_bytes or 32768, leaf_bytes) // page_size
        self.literal = literal_bytes or page_size
        if self.literal > page_size or page_size % self.literal or self.literal & (self.literal - 1):
            raise ValueError("literal size must be a power of two dividing the page size")

    # Chunk ranges of page ranges.
    def chunks(self, lo: int, hi: int) -> tuple[int, int]:
        """Chunk range `[a, b)` holding the message bytes of pages `[lo, hi)`."""
        a = lo * self.page // CHUNK
        b = min(self.tree.count, -(-min(self.size, hi * self.page) // CHUNK))
        return a, max(b, a + 1)

    def output(self, lo: int, hi: int, root: bool = False) -> int:
        a, b = self.chunks(lo, hi)
        return self.tree.output(a, b, root)

    # Lean fragments.
    @property
    def ptype(self) -> str:
        return f"PackedLog {self.log}"

    def out_expr(self, root: bool, tree: str, first: int) -> str:
        r = "true" if root else "false"
        if self.half:
            return f"halfOutput {r} {self.size} {tree} {first}"
        return f"treeOutput {r} {self.g} {self.size} {tree} {first}"

    def path(self, module: str) -> Path:
        return self.out / Path(*module.split(".")).with_suffix(".lean")

    def header(self, module: str, imports: list[str]) -> list[str]:
        lines = ["module", "", "public import Silmaril.Crypto.Blake3.Layout.Thms"]
        lines += [f"public import {m}" for m in imports]
        lines += ["", "@[expose] public section", "", f"namespace {module}", "",
                  "open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Layout", ""]
        return lines

    def lb_term(self, lo: int, hi: int, leaf, indent: str = "  ") -> list[str]:
        """The left-balanced tree over pages `[lo, hi)`; `leaf(lo, hi)` names a subtree or `None`."""
        assert hi > lo
        name = leaf(lo, hi)
        if name is not None:
            return [indent + name]
        mid = lo + left_leaves(hi - lo)
        return ([f"{indent}(.node (by decide)"] + self.lb_term(lo, mid, leaf, indent + "  ")
                + self.lb_term(mid, hi, leaf, indent + "  ") + [f"{indent})"])

    def cert_term(self, lo: int, hi: int, child, root: bool = False) -> str:
        """A proof that the output of the subtree over pages `[lo, hi)` equals its parent form,
        from the children's certificates `child(lo, hi)`."""
        name = child(lo, hi)
        if name is not None:
            return name
        n = hi - lo
        mid = lo + left_leaves(n)
        left = self.cert_term(lo, mid, child)
        right = self.cert_term(mid, hi, child)
        r = "true" if root else "false"
        if self.half:
            return (f"(halfOutput_node {r} {self.size} {n} {lo} {mid} _ _ (by decide) (by decide) _ _ "
                    f"(by decide +kernel)\n      {left}\n      {right})")
        return (f"(treeOutput_node {r} {self.g} {self.size} {n} {lo} {mid} _ _ (by decide) _ _ "
                f"(by decide +kernel)\n      {left}\n      {right})")

    def write_module(self, module: str, lines: list[str]) -> None:
        p = self.path(module)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("\n".join(lines) + "\n", encoding="utf-8")

    # Certificate units.
    def full(self, lo: int, hi: int) -> bool:
        return hi * self.page <= self.size

    def units(self, lo: int, hi: int) -> list[tuple[int, int]]:
        """Split pages `[lo, hi)` along the left-balanced tree into certified units: full
        power-of-two groups of at most `batch` pages (one wide batch each), and single pages or
        partial chunk pairs (direct evaluation)."""
        n = hi - lo
        if self.mode == "staged-serial":
            return [(lo, hi)]
        if n == 1 or (self.half and n == 2):
            return [(lo, hi)]
        if n & (n - 1) == 0 and n <= self.batch and self.full(lo, hi):
            return [(lo, hi)]
        mid = lo + left_leaves(n)
        return self.units(lo, mid) + self.units(mid, hi)

    def unit_proof(self, lo: int, hi: int, tree: str) -> str:
        n = hi - lo
        if self.mode == "staged" and self.full(lo, hi) and n & (n - 1) == 0 and (not self.half or n >= 2):
            q = n.bit_length() - 1
            if self.half:
                return (f"(halfOutput_wide {self.size} {q - 1} {tree} {lo} (by decide +kernel) "
                        f"(by decide +kernel)).trans (by decide +kernel)")
            return (f"(treeOutput_wide {self.g} {self.size} {q} {tree} {lo} (by decide +kernel)).trans "
                    f"(by decide +kernel)")
        return "by decide +kernel"

    def compose(self, lo: int, hi: int, own: bool, root: bool = False) -> str:
        """Proof that the subtree over `[lo, hi)` has its literal output, from the certificates
        already emitted for smaller ranges."""
        lookup = lambda a, b: None if own and (a, b) == (lo, hi) else self.certs.get((a, b))

        def covered(a: int, b: int) -> bool:
            if lookup(a, b) is not None:
                return True
            if b - a == 1 or (self.half and b - a == 2):
                return False
            m = a + left_leaves(b - a)
            return covered(a, m) and covered(m, b)

        if not covered(lo, hi):
            return "by decide +kernel"
        return f"{self.cert_term(lo, hi, lookup, root)}.trans\n    (by decide +kernel)"

    # Modules.
    def leaf(self, tile: Tile) -> str:
        module = f"{self.root_module}.{tile.name}"
        lines = self.header(module, [])
        for i in range(tile.start, tile.stop):
            chunk = self.data[i * self.page:(i + 1) * self.page]
            if self.literal == self.page:
                lines.append(f"def page_{i:08d} : Nat := 0x{int.from_bytes(chunk, 'little'):x}")
                lines.append(f"def sector_{i:08d} : {self.ptype} :=")
                lines.append(f"  PackedNat.ofNatLt page_{i:08d} (by decide +kernel)")
            else:
                # The page as a balanced `PackedLog.join` of smaller literals, low bytes first.
                k = self.page // self.literal
                llog = self.literal.bit_length() - 1
                parts = []
                for j in range(k):
                    piece = chunk[j * self.literal:(j + 1) * self.literal]
                    lines.append(f"def page_{i:08d}_{j} : Nat := 0x{int.from_bytes(piece, 'little'):x}")
                    parts.append(f"(PackedNat.ofNatLt (bits := 8 * 2 ^ {llog}) page_{i:08d}_{j} (by decide +kernel))")
                while len(parts) > 1:
                    parts = [f"(PackedLog.join {parts[2 * m]} {parts[2 * m + 1]})" for m in range(len(parts) // 2)]
                lines.append(f"def sector_{i:08d} : {self.ptype} :=")
                lines.append(f"  {parts[0]}")
            lines.append("")
        units = self.units(tile.start, tile.stop) if self.mode != "direct" else [(tile.start, tile.stop)]
        named = len(units) > 1
        leaf = lambda lo, hi: f"(.leaf sector_{lo:08d})" if hi - lo == 1 else None
        if named:
            for lo, hi in units:
                lines.append(f"def unit_{lo:08d} : LBTree ({self.ptype}) {hi - lo} :=")
                lines += self.lb_term(lo, hi, leaf)
                lines.append("")
                if self.mode != "direct":
                    lines.append(f"theorem unit_{lo:08d}_eq : {self.out_expr(False, f'unit_{lo:08d}', lo)} =")
                    lines.append(f"    0x{self.output(lo, hi):x} :=")
                    lines.append(f"  {self.unit_proof(lo, hi, f'unit_{lo:08d}')}")
                    lines.append("")
                    self.certs[(lo, hi)] = f"{module}.unit_{lo:08d}_eq"
            spans = {u: f"unit_{u[0]:08d}" for u in units}
            tree_leaf = lambda lo, hi: spans.get((lo, hi))
        else:
            tree_leaf = leaf
        n = tile.stop - tile.start
        lines.append(f"def tree : LBTree ({self.ptype}) {n} :=")
        lines += self.lb_term(tile.start, tile.stop, tree_leaf)
        lines.append("")
        if self.mode != "direct":
            lines.append(f"def cv : Nat := 0x{self.output(tile.start, tile.stop):x}")
            lines.append("")
            lines.append(f"theorem cv_eq : {self.out_expr(False, 'tree', tile.start)} = cv :=")
            if named:
                lines.append("  " + self.compose(tile.start, tile.stop, own=True))
            else:
                lines.append("  " + self.unit_proof(tile.start, tile.stop, "tree"))
            lines.append("")
            self.certs[(tile.start, tile.stop)] = f"{module}.cv_eq"
        lines.append(f"end {module}")
        self.write_module(module, lines)
        self.registry.append({"kind": "leaf", "module": module, "level": 0,
                              "start_page": tile.start, "end_page": tile.stop, "units": len(units)})
        return module

    def branch(self, tile: Tile, root: bool = False) -> tuple[str, list[tuple[int, int, str]]]:
        children: list[tuple[int, int, str]] = []
        if root and self.npages == 0:
            pass
        elif root and self.layout.chosen_mode == "tiny":
            children.append((0, self.npages, self.leaf(Tile(0, 0, 0, self.npages))))
        else:
            for child in self.layout.child_tiles(tile):
                if child.level == 0:
                    children.append((child.start, child.stop, self.leaf(child)))
                else:
                    children.append((child.start, child.stop, self.branch(child)[0]))
        module = self.root_module if root else f"{self.root_module}.{tile.name}"
        lines = self.header(module, [m for _, _, m in children])
        spans = {(lo, hi): m for lo, hi, m in children}
        n = tile.stop - tile.start
        if n:
            lines.append(f"def tree : LBTree ({self.ptype}) {n} :=")
            lines += self.lb_term(tile.start, tile.stop,
                                  lambda lo, hi: f"{spans[(lo, hi)]}.tree" if (lo, hi) in spans else None)
            lines.append("")
        if self.mode != "direct" and not root:
            lines.append(f"def cv : Nat := 0x{self.output(tile.start, tile.stop):x}")
            lines.append("")
            lines.append(f"theorem cv_eq : {self.out_expr(False, 'tree', tile.start)} = cv :=")
            if (tile.start, tile.stop) in spans:
                lines.append(f"  {spans[(tile.start, tile.stop)]}.cv_eq")
            else:
                lines.append("  " + self.compose(tile.start, tile.stop, own=True))
            lines.append("")
            self.certs[(tile.start, tile.stop)] = f"{module}.cv_eq"
        if root:
            lines += self.root_lines()
        lines.append(f"end {module}")
        self.write_module(module, lines)
        self.registry.append({"kind": "root" if root else "branch", "module": module, "level": tile.level,
                              "start_page": tile.start, "end_page": tile.stop,
                              "children": [m for _, _, m in children]})
        return module, children

    def root_lines(self) -> list[str]:
        digest = self.tree.digest()
        bytes_lit = "[" + ", ".join(f"0x{b:02x}" for b in digest) + "]"
        lines = [f"def size : Nat := {self.size}", ""]
        pt = ".empty" if self.npages == 0 else "(.tree tree)"
        lines.append(f"def file : PagedBytes ({self.ptype}) := ofPageTree size {pt} (by decide +kernel)")
        lines.append("")
        lines.append(f"/-- The BLAKE3 digest `{digest.hex()}`. -/")
        lines.append(f"def digest : Crypto.Blake3.Bytes := {bytes_lit}")
        lines.append("")
        hash_fn = "halfHash file" if self.half else f"hash {self.g} file"
        spec = "halfHash_eq_hashFold file" if self.half else f"hash_eq_hashFold {self.g} file"
        of_output = "halfHashFold_of_output file" if self.half else f"hashFold_of_output {self.g} file"
        single = self.npages == 1 or (self.half and self.npages == 2)
        if self.mode == "direct" or self.npages == 0:
            lines.append("theorem hash_eq : hashFold compress32 file.toBytes = digest :=")
            lines.append(f"  ({spec}).symm.trans (by decide +kernel : {hash_fn} = digest)")
        else:
            lines.append(f"def root : Nat := 0x{self.output(0, self.npages, True):x}")
            lines.append("")
            lines.append(f"theorem root_eq : {self.out_expr(True, 'tree', 0)} = root :=")
            if single:
                lines.append("  by decide +kernel")
            else:
                lines.append("  " + self.compose(0, self.npages, own=True, root=True))
            lines.append("")
            lines.append("theorem hash_eq : hashFold compress32 file.toBytes = digest :=")
            lines.append(f"  {of_output} root_eq (by decide +kernel)")
        lines.append("")
        return lines

    def bridge(self, hdd: str) -> None:
        """A module transferring the digest to the HDD file of the same bytes (`File.toList`)."""
        module = f"{self.root_module}.Hdd"
        lines = ["module", "", "public import Silmaril.Machine.HDD.Pages.Thms",
                 "public import Silmaril.Crypto.Blake3.Layout.Thms", f"public import {hdd}",
                 f"public import {self.root_module}", "", "@[expose] public section", "",
                 f"namespace {module}", "",
                 "open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Layout Silmaril.Machine.HDD", ""]
        pages = "[]" if self.npages == 0 else f"{self.root_module}.tree.leaves"
        lines += [
            "/-- The HDD file's logical bytes are the page tree's: its first pages are the tree's leaves",
            "(one comparison per page), and both cut at the same length. -/",
            f"theorem toList_eq : {hdd}.file.toList = {self.root_module}.file.toBytes :=",
            f"  File.toList_eq_of_pagesAgree {hdd}.file {pages} (by decide +kernel) (by decide +kernel)",
            "",
            "/-- **The HDD file hashes to the digest.** -/",
            f"theorem hash_eq : hashFold compress32 {hdd}.file.toList = {self.root_module}.digest := by",
            f"  rw [toList_eq]; exact {self.root_module}.hash_eq",
            "", f"end {module}"]
        self.write_module(module, lines)
        self.registry.append({"kind": "bridge", "module": module, "level": -1, "start_page": 0,
                              "end_page": self.npages, "children": [self.root_module], "external": [hdd]})

    def write(self, hdd: str | None = None) -> None:
        self.branch(Tile(self.layout.root_level, 0, 0, self.npages), root=True)
        if hdd:
            self.bridge(hdd)
        (self.out / "Registry.jsonl").write_text(
            "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.registry), encoding="utf-8")
        manifest = {
            "schema": "silmaril.blake3-layout", "schema_version": 1, "name": self.name,
            "module": self.root_module, "size": self.size, "blake3": self.tree.digest().hex(),
            "page_size": self.page, "leaf_bytes": self.layout.leaf_bytes, "fanout": self.layout.fanout,
            "layout": self.layout.chosen_mode, "mode": self.mode, "pages": self.npages,
            "chunks": self.tree.count, "modules": len(self.registry),
        }
        (self.out / "Store.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("source", type=Path)
    ap.add_argument("output", type=Path, help="new directory")
    ap.add_argument("--name", required=True)
    ap.add_argument("--page-size", type=int, choices=(512, 1024, 4096), default=4096)
    ap.add_argument("--leaf-bytes", type=int, default=131072,
                    help="leaf module span (the HDD fixture uses 32768; 131072 was fastest measured)")
    ap.add_argument("--fanout", type=int, default=16,
                    help="branch module fanout (the HDD fixture uses 4; 16 was fastest measured)")
    ap.add_argument("--layout", choices=("auto", "tiny", "hierarchical"), default="auto")
    ap.add_argument("--mode", choices=MODES, default="staged")
    ap.add_argument("--hdd-module", default=None,
                    help="also emit `<root>.Hdd`, proving the digest of this HDD root module's `file`")
    ap.add_argument("--batch-bytes", type=int, default=None,
                    help="largest full group certified by one wide batch (default: 32768, at most --leaf-bytes)")
    ap.add_argument("--literal-bytes", type=int, default=None,
                    help="write each page as PackedLog.join of literals of this size (default: one per page)")
    args = ap.parse_args()
    if not NAME.fullmatch(args.name):
        ap.error("--name must start with an ASCII capital and use only letters, digits and underscores")
    if args.output.exists():
        ap.error(f"{args.output} exists")
    data = args.source.read_bytes()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    tmp = Path(tempfile.mkdtemp(prefix=f".{args.output.name}-", dir=args.output.parent))
    try:
        Store(data, tmp, args.name, args.page_size, args.leaf_bytes, args.fanout, args.mode, args.layout,
              args.literal_bytes, args.batch_bytes).write(args.hdd_module)
        tmp.rename(args.output)
    finally:
        if tmp.exists():
            shutil.rmtree(tmp)
    return 0


if __name__ == "__main__":
    sys.exit(main())

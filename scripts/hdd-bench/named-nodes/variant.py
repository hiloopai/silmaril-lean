#!/usr/bin/env python3
"""Create a same-layout HDD store with named binary nodes inside each leaf."""
from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import sys

@dataclass
class Node:
    kind: str
    text: str = ""
    children: tuple["Node", "Node"] | None = None
    height: int = 0


def parse(lines, index=0):
    line = lines[index].strip()
    if line == "(.branch":
        left, index = parse(lines, index + 1)
        right, index = parse(lines, index)
        if lines[index].strip() != ")":
            raise ValueError("unbalanced branch")
        return Node("branch", children=(left, right), height=left.height + 1), index + 1
    if line.startswith("(.leaf ") or line == ".zero":
        return Node("term", text=line, height=0), index + 1
    raise ValueError(f"unexpected tree line {line!r}")


def rewrite_leaf(path: Path, destination: Path) -> None:
    text = path.read_text()
    marker = "def tree : Tree "
    start = text.index(marker)
    theorem = text.index("theorem ", start)
    header = text[start:theorem]
    match = re.search(r"def tree : Tree (\d+) (\d+) :=", header)
    if not match:
        raise ValueError(f"unexpected tree header in {path}")
    page_log, declared_height = map(int, match.groups())
    tree_lines = [line for line in header[header.index("\n") + 1:].splitlines() if line.strip()]
    root, consumed = parse(tree_lines)
    if consumed != len(tree_lines):
        raise ValueError(f"unparsed tree in {path}")
    declarations = []
    counter = {}
    paths = []

    def emit(node: Node) -> tuple[str, list[int]]:
        if node.kind == "term":
            index = len(paths)
            paths.append([])
            return node.text.replace("(.leaf ", "(Tree.leaf "), [index]
        left, left_indices = emit(node.children[0])
        right, right_indices = emit(node.children[1])
        height = node.height
        index = counter.get(height, 0)
        counter[height] = index + 1
        name = f"named_{height}_{index:03d}"
        declarations.append(f"def {name} : Tree {page_log} {height} := .branch {left} {right}\n")
        declarations.append(f"theorem {name}_eq : {name} = .branch {left} {right} := rfl\n")
        half = 2 ** ((height - 1) + page_log)
        declarations.append(f"theorem {name}_left (off count : Nat) (hn : count ≠ 0)\n"
                            f"    (h : off + count ≤ {half}) : {name}.readRange off count = {left}.readRange off count := by\n"
                            f"  rw [{name}_eq, Tree.readRange_branch_left _ _ hn (by change off + count ≤ {half}; exact h)]\n")
        declarations.append(f"theorem {name}_right (off count : Nat) (hn : count ≠ 0)\n"
                            f"    (h : {half} ≤ off) : {name}.readRange off count = {right}.readRange (off - {half}) count := by\n"
                            f"  rw [{name}_eq, Tree.readRange_branch_right _ _ hn h]\n"
                            "  simp only [capacity]\n")
        for leaf_index in left_indices + right_indices:
            paths[leaf_index].append(name)
        return name, left_indices + right_indices

    root_name, _ = emit(root)
    if root.kind != "branch":
        raise ValueError(f"leaf tree has no binary node in {path}")
    proof_text = text[theorem:]
    chunks = re.split(r"(?=theorem )", proof_text)
    rewritten_chunks = []
    for chunk in chunks:
        match_offset = re.search(r"tree\.readRange \(?(\d+) \+ off", chunk)
        if match_offset:
            leaf_index = int(match_offset.group(1)) // (2 ** page_log)
            names = " ".join(["tree", *reversed(paths[leaf_index])])
            chunk = chunk.replace("  unfold tree\n", f"  unfold {names}\n", 1)
        rewritten_chunks.append(chunk)
    rewritten = "".join(rewritten_chunks)
    generated = ("\n".join(declarations) + f"\ndef tree : Tree {page_log} {declared_height} := {root_name}\n\n" + rewritten)
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(text[:start] + generated)


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("usage: variant.py GENERATED_A GENERATED_B")
    source, destination = map(Path, sys.argv[1:])
    if destination.exists():
        raise SystemExit(f"destination exists: {destination}")
    shutil.copytree(source, destination)
    for path in source.rglob("*.lean"):
        relative = path.relative_to(source)
        if relative.name.startswith("Leaf_"):
            rewrite_leaf(path, destination / relative)

if __name__ == "__main__":
    main()

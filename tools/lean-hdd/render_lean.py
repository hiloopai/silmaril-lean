"""Emit declarations and local routing proofs against Machine.HDD.Thms."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TextIO


@dataclass(frozen=True)
class Binding:
    kind: str
    start_page: int
    height: int
    target: str = ""

    @property
    def name(self) -> str:
        if self.kind == "child":
            return f"route_{self.target.rsplit('.', 1)[-1]}"
        return f"{self.kind}_{self.start_page:08d}_{self.height:02d}"

    @property
    def term(self) -> str:
        if self.kind == "zero":
            return ".zero"
        if self.kind == "child":
            return f"{self.target}.tree"
        return f"(.leaf {self.target})"


def render_tree(stream: TextIO, page_log: int, start: int, height: int,
                bindings: list[Binding]) -> list[Binding]:
    """Render a local binary tree and one range fact for each terminal."""
    terminals: list[tuple[Binding, tuple[tuple[bool, int], ...]]] = []

    def term(first: int, h: int, lo: int, hi: int,
             steps: tuple[tuple[bool, int], ...], indent: str) -> None:
        if lo == hi:
            binding = Binding("zero", first, h)
        elif hi == lo + 1 and bindings[lo].height == h:
            binding = bindings[lo]
        else:
            half = 1 << (h - 1)
            mid = lo
            while mid < hi and bindings[mid].start_page < first + half:
                mid += 1
            stream.write(f"{indent}(.branch\n")
            term(first, h - 1, lo, mid, steps + ((False, half << page_log),), indent + "  ")
            term(first + half, h - 1, mid, hi, steps + ((True, half << page_log),), indent + "  ")
            stream.write(f"{indent})\n")
            return
        stream.write(f"{indent}{binding.term}\n")
        terminals.append((binding, steps))

    stream.write(f"def tree : Tree {page_log} {height} :=\n")
    term(start, height, 0, len(bindings), (), "  ")
    stream.write("\n")

    for binding, steps in terminals:
        offset = (binding.start_page - start) << page_log
        width = 1 << (binding.height + page_log)
        if binding.kind == "child":
            observed = f"{binding.target}.tree.readRange off count"
        elif binding.kind == "source":
            observed = f"(Sector.toBytes {binding.target}).readClipped off count"
        else:
            observed = "KBytes.zeros count"
        stream.write(f"theorem {binding.name} (off count : Nat) (_hn : count ≠ 0)\n"
                     f"    (_h : off + count ≤ {width}) :\n")
        stream.write(f"    tree.readRange ({offset} + off) count = {observed} := by\n")
        stream.write("  unfold tree\n")
        for right, half in steps:
            if right:
                child_height = half.bit_length() - 1 - page_log
                stream.write(f"  rw [Tree.readRange_branch_right _ _ (off := {offset} + off) _hn\n"
                             f"    (by change {half} ≤ {offset} + off; omega),\n"
                             f"    show capacity {page_log} {child_height} = {half} by decide,\n"
                             f"    show {offset} + off - {half} = {offset - half} + off by omega]\n")
                offset -= half
            else:
                stream.write(f"  rw [Tree.readRange_branch_left _ _ (off := {offset} + off) _hn\n"
                             f"    (by change {offset} + off + count ≤ {half}; omega)]\n")
        stream.write("  all_goals simp only [Nat.zero_add]\n")
        if binding.kind == "zero":
            stream.write("  rw [Tree.readRange_zero, Nat.min_eq_left]\n"
                         f"  change count ≤ {width} - off\n"
                         "  omega\n")
        else:
            stream.write("  all_goals rfl\n")
        stream.write("\n")
    return [binding for binding, _ in terminals]


def render_file(stream: TextIO, page_log: int, height: int, length: int) -> list[str]:
    stream.write(f"""def fileLength : Nat := {length}

def file : File {page_log} :=
  ⟨{height}, fileLength, tree, by decide⟩

theorem length_toList : file.toList.length = fileLength :=
  File.length_toList file

theorem readRange_inFile {{off count : Nat}} (hn : count ≠ 0)
    (h : off + count ≤ fileLength) : file.readRange off count = tree.readRange off count :=
  File.readRange_eq_root file hn h

theorem readRange_eof {{off : Nat}} (h : fileLength ≤ off) (count : Nat) :
    file.readRange off count = KBytes.empty :=
  File.readRange_eof file h count

theorem readByte_eof {{off : Nat}} (h : fileLength ≤ off) : file.readByte off = 0 :=
  File.readByte_eof file h

""")
    return ["length_toList", "readRange_inFile", "readRange_eof", "readByte_eof"]

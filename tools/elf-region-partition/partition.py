#!/usr/bin/env python3
"""Propose a lossless named region hierarchy over the bytes of an ELF64 file.

The output is an untrusted `silmaril.region-partition.v0` manifest (see
docs/projects/elf-region-partition.md). It has three parts:

* `tokens`: the primary partition. It is ordered, gap-free and made of
  positive-length half-open byte spans `[offset, offset + length)` in file
  coordinates. Padding and unclaimed bytes are explicit tokens, so no byte
  is dropped.
* `cst_nodes`: a laminar branch/leaf tree over those tokens. Every leaf is
  exactly one token. A node records its absolute span, its offset relative to
  its parent, its parent and its order among its siblings.
* `views`: secondary intervals that may overlap the tree or each other. These
  are every segment and section with both file and virtual-memory
  coordinates, NOBITS sections, symbols, and extents proposed by plugins.
  Each row says how it relates to the tree.

Offset proposals come from separate plugin files (`propose.py`). They may only
cut a section leaf into smaller leaves and tag them. They never rename or
reshape a header, segment or section node, and the tool records them as
heuristic.

Usage: partition.py ELF [--proposals FILE]... [--budget N] [--label L] > manifest.json
"""

import argparse
import bisect
import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elfmodel  # noqa: E402

SCHEMA = "silmaril.region-partition.v0"
PROPOSAL_SCHEMA = "silmaril.region-partition.proposals.v0"
META_LIMIT = 1024


def digest(blob):
    """A cache key for a token's bytes. It is not an equality proof."""
    return hashlib.sha256(blob).hexdigest()[:32]


class Node:
    def __init__(self, kind, name, offset, length, meta=None, provenance="elf-tables"):
        self.kind, self.name, self.offset, self.length = kind, name, offset, length
        self.meta = meta or {}
        self.provenance = provenance
        self.children = []
        self.parent = None

    @property
    def stop(self):
        return self.offset + self.length

    def contains(self, other):
        return self.offset <= other.offset and other.stop <= self.stop


def candidates(elf):
    """Structural intervals in priority order; later ones nest inside earlier ones."""
    h = elf.header
    out = []
    for seg in elf.segments:
        if seg.p_type == 1 and seg.filesz:
            out.append(Node("segment_load", f"load{seg.index}", seg.offset, seg.filesz,
                            {"phdr": seg.index, "flags": seg.flags}))
    out.append(Node("elf_header", "ehdr", 0, h["e_ehsize"]))
    if h["e_phnum"]:
        out.append(Node("program_header_table", "phdrs", h["e_phoff"],
                        h["e_phentsize"] * h["e_phnum"]))
        for seg in elf.segments:
            out.append(Node("program_header", f"phdr{seg.index}",
                            h["e_phoff"] + seg.index * h["e_phentsize"], h["e_phentsize"],
                            {"p_type": seg.type_name}))
    if h["e_shnum"]:
        out.append(Node("section_header_table", "shdrs", h["e_shoff"],
                        h["e_shentsize"] * h["e_shnum"]))
        for sec in elf.sections:
            out.append(Node("section_header", f"shdr{sec.index}",
                            h["e_shoff"] + sec.index * h["e_shentsize"], h["e_shentsize"],
                            {"section": sec.name}))
    for sec in elf.sections:
        if sec.index and sec.file_length:
            out.append(Node("section", sec.name, sec.offset, sec.size,
                            {"shndx": sec.index, "sh_type": sec.sh_type, "flags": sec.flags,
                             "addr": sec.addr}))
    # Larger intervals first at equal offsets, so containers precede contents.
    head = [n for n in out if n.kind == "segment_load"]
    rest = sorted((n for n in out if n.kind != "segment_load"),
                  key=lambda n: (n.offset, -n.length))
    return head + rest


def build_tree(elf, size):
    root = Node("file", "file", 0, size)
    accepted = [root]
    rejected = []
    for cand in candidates(elf):
        if cand.length == 0:
            continue
        clash = None
        for node in accepted:
            if node is root:
                continue
            if (node.offset == cand.offset and node.length == cand.length
                    and node.kind == cand.kind):
                clash = ("alias", node)
                break
            disjoint = cand.stop <= node.offset or node.stop <= cand.offset
            if not (disjoint or node.contains(cand) or cand.contains(node)):
                clash = ("crosses", node)
                break
        if clash:
            rejected.append((cand, clash))
            continue
        accepted.append(cand)
    # Parent: the smallest earlier accepted interval that contains the candidate.
    # Equal spans of different kinds nest in acceptance order (a section that is
    # exactly a load's file bytes becomes that load's only child).
    for k, node in enumerate(accepted[1:], start=1):
        parent = min(((p.length, -j), p) for j, p in enumerate(accepted[:k])
                     if p.contains(node))[1]
        node.parent = parent
        parent.children.append(node)
    return root, accepted, rejected


def fill_gaps(node, blob):
    """Make every byte of every branch belong to exactly one child."""
    if not node.children:
        return
    node.children.sort(key=lambda c: c.offset)
    filled, cursor = [], node.offset
    for child in node.children + [None]:
        stop = child.offset if child else node.stop
        if cursor < stop:
            chunk = blob[cursor:stop]
            kind = "padding" if not any(chunk) else "gap"
            gap = Node(kind, f"{kind}@+{cursor - node.offset:#x}", cursor, stop - cursor, provenance="fill")
            gap.parent = node
            filled.append(gap)
        if child:
            filled.append(child)
            cursor = child.stop
    node.children = filled
    for child in node.children:
        fill_gaps(child, blob)


def load_proposals(paths, sha256):
    cuts, extents, sources = [], [], []
    for path in paths:
        data = json.loads(Path(path).read_text())
        if data.get("schema") != PROPOSAL_SCHEMA:
            raise SystemExit(f"{path}: expected schema {PROPOSAL_SCHEMA}")
        if data.get("input_sha256") != sha256:
            raise SystemExit(f"{path}: proposals are for another input")
        sources.append({"source": data["source"], "cuts": len(data["cuts"]),
                        "extents": len(data.get("extents", []))})
        for cut in data["cuts"]:
            cuts.append((cut["offset"], cut["kind"], cut.get("name"), data["source"]))
        for ext in data.get("extents", []):
            extents.append(dict(ext, source=data["source"]))
    return cuts, extents, sources


def leaves(node):
    if not node.children:
        yield node
    for child in node.children:
        yield from leaves(child)


def apply_extents(root, extents, blob, refused):
    """Make proposed extents that lie inside one section leaf into child branches.

    An extent that crosses a section boundary, overlaps another extent without
    being equal to it, or covers the whole section stays a view only.
    """
    section_leaves = sorted((l for l in leaves(root) if l.kind == "section"),
                            key=lambda l: l.offset)
    starts = [l.offset for l in section_leaves]
    by_leaf = {}
    for ext in sorted(extents, key=lambda e: (e["offset"], -e["length"])):
        a, b = ext["offset"], ext["offset"] + ext["length"]
        i = bisect.bisect_right(starts, a) - 1
        if ext["length"] <= 0 or i < 0 or b > section_leaves[i].stop:
            refused["extent_not_in_one_section"] += 1
            continue
        leaf = section_leaves[i]
        if (a, b) == (leaf.offset, leaf.stop):
            refused["extent_is_whole_section"] += 1
            continue
        placed = by_leaf.setdefault(id(leaf), (leaf, []))[1]
        if placed and a < placed[-1].stop:
            refused["extent_overlaps_extent"] += 1
            continue
        node = Node(ext.get("kind", "extent"), ext.get("name") or f"extent@+{a - leaf.offset:#x}",
                    a, b - a, provenance=f"heuristic:{ext['source']}")
        node.parent = leaf
        placed.append(node)
        ext["_node"] = node
    for leaf, placed in by_leaf.values():
        leaf.children = placed
        fill_gaps(leaf, blob)


def apply_cuts(root, cuts, refused):
    """Split leaves inside sections at proposed offsets."""
    targets = sorted((l for l in leaves(root)
                      if l.kind == "section" or l.provenance.startswith("heuristic")
                      or (l.parent is not None and l.parent.kind == "section")),
                     key=lambda l: l.offset)
    starts = [l.offset for l in targets]
    by_leaf = {}
    for offset, kind, name, source in cuts:
        i = bisect.bisect_right(starts, offset) - 1
        if i < 0 or not (targets[i].offset <= offset < targets[i].stop):
            boundary = i >= 0 and offset == targets[i].stop
            refused["on_existing_boundary" if boundary else "outside_section"] += 1
            continue
        leaf = targets[i]
        by_leaf.setdefault(id(leaf), (leaf, {}))[1].setdefault(offset, (kind, name, source))
    for leaf, marks in by_leaf.values():
        points = sorted(marks)
        if points == [leaf.offset]:
            # The only cut is the leaf's own start: nothing to split.
            refused["on_existing_boundary"] += 1
            continue
        bounds = ([leaf.offset] if points[0] != leaf.offset else []) + points + [leaf.stop]
        for a, b in zip(bounds, bounds[1:]):
            if a in marks:
                kind, name, source = marks[a]
                child = Node(kind, name or f"{kind}@+{a - leaf.offset:#x}", a, b - a,
                             provenance=f"heuristic:{source}")
            else:
                child = Node("unlabeled", f"unlabeled@+{a - leaf.offset:#x}", a, b - a,
                             provenance="fill")
            child.parent = leaf
            leaf.children.append(child)


def apply_budget(root, budget):
    """Split leaves longer than the token budget into fixed-size chunk leaves."""
    if not budget:
        return 0
    split = 0
    for leaf in list(leaves(root)):
        if leaf.length <= budget:
            continue
        split += 1
        for a in range(leaf.offset, leaf.stop, budget):
            b = min(a + budget, leaf.stop)
            child = Node("chunk", f"chunk@+{a - leaf.offset:#x}", a, b - a, provenance="budget")
            child.parent = leaf
            leaf.children.append(child)
        leaf.meta = dict(leaf.meta, budget_split=budget)
    return split


def bounded(meta):
    text = json.dumps(meta, sort_keys=True, separators=(",", ":"))
    if len(text.encode()) > META_LIMIT:
        raise SystemExit(f"metadata exceeds {META_LIMIT} bytes: {text[:80]}...")
    return meta


def views(elf, accepted, rejected, extents, node_ids):
    rows = []
    tree_by_key = {(n.kind, n.name): n for n in accepted}
    rejected_by_key = {(c.kind, c.name): clash for c, clash in rejected}

    def relation(kind, name, file_length):
        if file_length == 0:
            return "no_file_bytes", None
        if (kind, name) in tree_by_key:
            return "tree", node_ids[id(tree_by_key[(kind, name)])]
        if (kind, name) in rejected_by_key:
            how, other = rejected_by_key[(kind, name)]
            return how, node_ids[id(other)]
        return "overlay", None

    for seg in elf.segments:
        if seg.p_type == 1 or not seg.filesz:
            rel, node = relation("segment_load", f"load{seg.index}", seg.filesz)
        else:
            rel, node = "overlay", None
        rows.append({
            "view": "segment", "name": f"phdr{seg.index}:{seg.type_name}",
            "file_offset": seg.offset if seg.filesz else 0, "file_length": seg.filesz,
            "vaddr": seg.vaddr, "mem_length": seg.memsz, "nobits": False,
            "relation": rel, "node": node,
            "meta": {"p_type": seg.p_type, "flags": seg.flags, "align": seg.align,
                     "zero_fill": max(seg.memsz - seg.filesz, 0)}})
    for sec in elf.sections[1:]:
        rel, node = relation("section", sec.name, sec.file_length)
        rows.append({
            "view": "section", "name": sec.name,
            "file_offset": sec.offset if sec.file_length else 0,
            "file_length": sec.file_length, "vaddr": sec.addr,
            "mem_length": sec.size if sec.flags & elfmodel.SHF_ALLOC else 0,
            "nobits": sec.nobits, "relation": rel, "node": node,
            "meta": {"shndx": sec.index, "sh_type": sec.sh_type, "flags": sec.flags,
                     "recorded_sh_offset": sec.offset}})
    seen = {}
    for sym in elf.symbols():
        if sym.kind != elfmodel.STT_FUNC or not sym.size:
            continue
        off = elf.vaddr_to_offset(sym.value, sym.size)
        key = (off, sym.size)
        rel = "unmapped" if off is None else "overlay"
        rows.append({
            "view": "symbol", "name": sym.name, "file_offset": off or 0,
            "file_length": 0 if off is None else sym.size, "vaddr": sym.value,
            "mem_length": sym.size, "nobits": False, "relation": rel,
            "node": None, "alias_of": seen.get(key),
            "meta": {"table": sym.table, "index": sym.index}})
        seen.setdefault(key, len(rows) - 1)
    for ext in extents:
        node = ext.get("_node")
        rows.append({
            "view": "proposal_extent", "name": ext.get("name", ""),
            "file_offset": ext["offset"], "file_length": ext["length"],
            "vaddr": ext.get("vaddr", 0), "mem_length": ext["length"], "nobits": False,
            "relation": "tree" if node else "overlay",
            "node": node_ids[id(node)] if node else None,
            "meta": {"source": ext["source"], "kind": ext.get("kind", "extent")}})
    for i, row in enumerate(rows):
        row["id"] = i
        row["meta"] = bounded(row["meta"])
        row.setdefault("alias_of", None)
    return rows


def relate_overlays(rows, nodes):
    """Relate each overlay with file bytes to the deepest tree node holding it."""
    for row in rows:
        if row["relation"] not in ("overlay",) or not row["file_length"]:
            continue
        a, b = row["file_offset"], row["file_offset"] + row["file_length"]
        best = None
        for n in nodes:
            if n["offset"] <= a and b <= n["offset"] + n["length"]:
                if best is None or n["length"] <= best["length"]:
                    best = n
        exact = best["offset"] == a and best["length"] == b - a
        row["relation"] = "same_span" if exact else "within"
        row["node"] = best["id"]


def classify_extents(rows, tokens):
    """Mark proposal and symbol extents that cut across primary token boundaries."""
    starts = [t["offset"] for t in tokens]
    for row in rows:
        if row["view"] not in ("symbol", "proposal_extent") or not row["file_length"]:
            continue
        a, b = row["file_offset"], row["file_offset"] + row["file_length"]
        i = bisect.bisect_right(starts, a) - 1
        j = bisect.bisect_left(starts, b)
        row["meta"]["tokens"] = [i, j]
        row["meta"]["aligned"] = starts[i] == a and (j == len(starts) or starts[j] == b)


def manifest(blob, label, proposal_paths, budget):
    sha256 = hashlib.sha256(blob).hexdigest()
    elf = elfmodel.parse(blob)
    root, accepted, rejected = build_tree(elf, len(blob))
    fill_gaps(root, blob)
    cuts, extents, sources = load_proposals(proposal_paths, sha256)
    refused = dict.fromkeys(("extent_not_in_one_section", "extent_is_whole_section",
                             "extent_overlaps_extent", "outside_section",
                             "on_existing_boundary"), 0)
    apply_extents(root, extents, blob, refused)
    apply_cuts(root, cuts, refused)
    budget_split = apply_budget(root, budget)

    nodes, tokens, node_ids = [], [], {}

    def emit(node, order):
        nid = len(nodes)
        node_ids[id(node)] = nid
        row = {"id": nid, "parent": node_ids[id(node.parent)] if node.parent else None,
               "order": order, "kind": node.kind, "name": node.name,
               "offset": node.offset, "length": node.length,
               "rel_offset": node.offset - (node.parent.offset if node.parent else 0),
               "first_token": len(tokens), "token_count": 0,
               "leaf": not node.children, "provenance": node.provenance,
               "meta": bounded(node.meta)}
        nodes.append(row)
        if not node.children:
            tokens.append({"id": len(tokens), "offset": node.offset, "length": node.length,
                           "kind": node.kind, "name": node.name, "node": nid,
                           "digest": digest(blob[node.offset:node.stop])})
        for i, child in enumerate(node.children):
            emit(child, i)
        row["token_count"] = len(tokens) - row["first_token"]

    emit(root, 0)
    rows = views(elf, accepted, rejected, extents, node_ids)
    relate_overlays(rows, nodes)
    classify_extents(rows, tokens)
    return {
        "schema": SCHEMA,
        "input": {"label": label, "length": len(blob), "sha256": sha256},
        "producer": {"name": "tools/elf-region-partition/partition.py", "version": 0,
                     "coordinates": "file offsets; views also carry vaddr",
                     "token_budget": budget, "budget_split_leaves": budget_split,
                     "proposals": sources, "refused_cuts": refused},
        "tokens": tokens,
        "cst_nodes": nodes,
        "views": rows,
    }


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("elf")
    ap.add_argument("--proposals", action="append", default=[])
    ap.add_argument("--budget", type=int, default=0,
                    help="split leaves longer than this many bytes (0: no limit)")
    ap.add_argument("--label", default=None)
    args = ap.parse_args()
    blob = Path(args.elf).read_bytes()
    sys.stdout.write(dump(manifest(blob, args.label or Path(args.elf).name,
                                   args.proposals, args.budget)))


if __name__ == "__main__":
    main()

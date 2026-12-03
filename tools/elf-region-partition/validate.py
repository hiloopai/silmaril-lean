#!/usr/bin/env python3
"""Check a `silmaril.region-partition.v0` manifest against the bytes it describes.

The checks are independent of `partition.py` and report four separate verdicts:

* `coverage`: the primary tokens tile `[0, input.length)`. Their ids run
  0..n-1 in order, each has positive length, and each starts where the last
  one stopped.
* `byte_fidelity`: the file has the declared length and SHA-256, every token
  digest matches its bytes, and the tokens' bytes concatenate to the file.
  Digests are cache keys. Agreement here is a hash comparison, not a proof.
* `shape`: the CST rows form one tree rooted at `[0, length)`. Sibling orders
  are 0..k-1, the children of each branch tile their parent in order,
  `rel_offset` is the offset from the parent, and the token ranges are
  consistent. Every leaf is exactly one token and every token is one leaf.
  Views fit the file, NOBITS views have no file bytes, and every view node
  reference agrees with its stated relation. Metadata is a JSON object of
  at most 1024 bytes. Heuristic nodes carry no structural kind.
* `elf_tables`: a grammar check of the ELF table tokens only. Each header
  token re-parses at its offset, and the section and segment views agree with
  the parsed tables. It says nothing about code, CFGs or semantics.

Usage: validate.py MANIFEST FILE  (prints a JSON report; exit 1 on any failure)
"""

import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elfmodel  # noqa: E402

SCHEMA = "silmaril.region-partition.v0"
META_LIMIT = 1024
STRUCTURAL = {"file", "segment_load", "elf_header", "program_header_table",
              "program_header", "section_header_table", "section_header", "section"}


class Check:
    def __init__(self):
        self.errors = []

    def __call__(self, ok, msg):
        if not ok and len(self.errors) < 20:
            self.errors.append(msg)
        return ok

    def verdict(self, **extra):
        return {"ok": not self.errors, "errors": self.errors, **extra}


def coverage(m):
    c = Check()
    length = m["input"]["length"]
    cursor = 0
    for i, t in enumerate(m["tokens"]):
        c(t["id"] == i, f"token {i}: id {t['id']}")
        c(t["length"] > 0, f"token {i}: nonpositive length")
        c(t["offset"] == cursor, f"token {i}: starts at {t['offset']}, expected {cursor}")
        cursor = t["offset"] + t["length"]
    c(cursor == length, f"tokens end at {cursor}, file length is {length}")
    return c.verdict(tokens=len(m["tokens"]), covered=cursor)


def byte_fidelity(m, blob):
    c = Check()
    c(len(blob) == m["input"]["length"], "file length differs from input.length")
    c(hashlib.sha256(blob).hexdigest() == m["input"]["sha256"], "file SHA-256 differs")
    joined = hashlib.sha256()
    for t in m["tokens"]:
        chunk = blob[t["offset"]:t["offset"] + t["length"]]
        joined.update(chunk)
        if "digest" in t:
            c(hashlib.sha256(chunk).hexdigest()[:32] == t["digest"],
              f"token {t['id']}: digest mismatch")
    c(joined.hexdigest() == m["input"]["sha256"], "token bytes do not concatenate to the file")
    return c.verdict(method="sha256 of the concatenated token bytes and per-token digests")


def meta_ok(meta):
    return isinstance(meta, dict) and len(json.dumps(meta, sort_keys=True,
                                                     separators=(",", ":")).encode()) <= META_LIMIT


def shape(m):
    c = Check()
    nodes, tokens, length = m["cst_nodes"], m["tokens"], m["input"]["length"]
    for i, n in enumerate(nodes):
        c(n["id"] == i, f"node {i}: id {n['id']}")
    roots = [n for n in nodes if n["parent"] is None]
    if not c(len(roots) == 1, f"{len(roots)} roots"):
        return c.verdict()
    root = roots[0]
    c(root["offset"] == 0 and root["length"] == length, "root does not span the file")
    children = {}
    for n in nodes:
        c(meta_ok(n.get("meta", {})), f"node {n['id']}: metadata is not a bounded object")
        if n["parent"] is not None:
            if not c(0 <= n["parent"] < len(nodes), f"node {n['id']}: bad parent"):
                continue
            children.setdefault(n["parent"], []).append(n)
        if n.get("provenance", "").startswith("heuristic"):
            c(n["kind"] not in STRUCTURAL, f"node {n['id']}: heuristic node claims {n['kind']}")
    # Reachability from the root, which also rules out cycles.
    seen, stack = set(), [root["id"]]
    while stack:
        i = stack.pop()
        if i in seen:
            c(False, f"node {i}: reached twice")
            continue
        seen.add(i)
        stack.extend(k["id"] for k in children.get(i, []))
    c(len(seen) == len(nodes), f"{len(nodes) - len(seen)} nodes unreachable from the root")
    leaves = 0
    for n in nodes:
        kids = sorted(children.get(n["id"], []), key=lambda k: k["order"])
        if n["parent"] is not None:
            p = nodes[n["parent"]]
            c(n["rel_offset"] == n["offset"] - p["offset"], f"node {n['id']}: rel_offset")
        else:
            c(n["rel_offset"] == 0, "root rel_offset")
        if n["leaf"]:
            leaves += 1
            c(not kids, f"leaf {n['id']} has children")
            ok = c(n["token_count"] == 1 and 0 <= n["first_token"] < len(tokens),
                   f"leaf {n['id']}: not exactly one token")
            if ok:
                t = tokens[n["first_token"]]
                c(t["node"] == n["id"] and t["offset"] == n["offset"]
                  and t["length"] == n["length"] and t["kind"] == n["kind"]
                  and t["name"] == n["name"], f"leaf {n['id']}: token {t['id']} disagrees")
            continue
        if not c(kids, f"branch {n['id']} has no children"):
            continue
        c([k["order"] for k in kids] == list(range(len(kids))), f"branch {n['id']}: orders")
        cursor, first = n["offset"], n["first_token"]
        for k in kids:
            c(k["offset"] == cursor, f"branch {n['id']}: child {k['id']} leaves a gap or overlaps")
            c(k["first_token"] == first, f"branch {n['id']}: child {k['id']} token range")
            cursor += k["length"]
            first += k["token_count"]
        c(cursor == n["offset"] + n["length"], f"branch {n['id']}: children do not fill it")
        c(first == n["first_token"] + n["token_count"], f"branch {n['id']}: token count")
    c(leaves == len(tokens), f"{leaves} leaves for {len(tokens)} tokens")
    for t in tokens:
        c(0 <= t["node"] < len(nodes) and nodes[t["node"]]["leaf"]
          and nodes[t["node"]]["first_token"] == t["id"], f"token {t['id']}: node reference")
    relations = {}
    for v in m["views"]:
        relations[v["relation"]] = relations.get(v["relation"], 0) + 1
        c(meta_ok(v.get("meta", {})), f"view {v['id']}: metadata is not a bounded object")
        c(v["file_offset"] + v["file_length"] <= length, f"view {v['id']}: past end of file")
        if v["nobits"] or v["relation"] in ("no_file_bytes", "unmapped"):
            c(v["file_length"] == 0, f"view {v['id']}: NOBITS or unmapped view has file bytes")
        if v["relation"] in ("tree", "same_span", "within"):
            if not c(v["node"] is not None and 0 <= v["node"] < len(nodes),
                     f"view {v['id']}: missing node"):
                continue
            n = nodes[v["node"]]
            a, b = v["file_offset"], v["file_offset"] + v["file_length"]
            inside = n["offset"] <= a and b <= n["offset"] + n["length"]
            exact = n["offset"] == a and n["length"] == b - a
            c(exact if v["relation"] != "within" else inside,
              f"view {v['id']}: {v['relation']} node {n['id']} span disagrees")
        if v.get("alias_of") is not None:
            o = m["views"][v["alias_of"]]
            c((o["file_offset"], o["file_length"]) == (v["file_offset"], v["file_length"]),
              f"view {v['id']}: alias of a different range")
    return c.verdict(nodes=len(nodes), leaves=leaves, views=len(m["views"]),
                     view_relations=dict(sorted(relations.items())))


def elf_tables(m, blob):
    c = Check()
    try:
        elf = elfmodel.parse(blob)
    except elfmodel.ElfError as e:
        c(False, f"ELF tables do not parse: {e}")
        return c.verdict()
    h = elf.header
    expected = {("elf_header", 0, h["e_ehsize"])}
    for s in elf.segments:
        expected.add(("program_header", h["e_phoff"] + s.index * h["e_phentsize"], h["e_phentsize"]))
    for s in elf.sections:
        expected.add(("section_header", h["e_shoff"] + s.index * h["e_shentsize"], h["e_shentsize"]))
    have = {(n["kind"], n["offset"], n["length"]) for n in m["cst_nodes"]
            if n["kind"] in ("elf_header", "program_header", "section_header")}
    c(have == expected, f"header nodes differ from the parsed tables: "
      f"{len(expected - have)} missing, {len(have - expected)} extra")
    by_name = {}
    for v in m["views"]:
        by_name.setdefault((v["view"], v["name"]), []).append(v)
    for s in elf.segments:
        rows = by_name.get(("segment", f"phdr{s.index}:{s.type_name}"), [])
        if c(len(rows) == 1, f"segment {s.index}: {len(rows)} views"):
            v = rows[0]
            c((v["file_length"], v["vaddr"], v["mem_length"]) == (s.filesz, s.vaddr, s.memsz)
              and (not s.filesz or v["file_offset"] == s.offset), f"segment {s.index}: fields")
    for s in elf.sections[1:]:
        rows = [v for v in by_name.get(("section", s.name), []) if v["meta"].get("shndx") == s.index]
        if c(len(rows) == 1, f"section {s.index}: {len(rows)} views"):
            v = rows[0]
            c(v["nobits"] == s.nobits and v["file_length"] == s.file_length
              and v["vaddr"] == s.addr and (not s.file_length or v["file_offset"] == s.offset),
              f"section {s.index}: fields")
    secs = [n for n in m["cst_nodes"] if n["kind"] == "section"]
    for n in secs:
        idx = n["meta"].get("shndx")
        ok = isinstance(idx, int) and 0 < idx < len(elf.sections)
        if c(ok, f"node {n['id']}: section node without shndx"):
            s = elf.sections[idx]
            c((s.name, s.offset, s.file_length) == (n["name"], n["offset"], n["length"]),
              f"node {n['id']}: section node disagrees with shdr {idx}")
    return c.verdict(scope="ELF header, program and section header tables, and section and "
                           "segment views; no code, CFG or semantic claim")


def validate(m, blob):
    if m.get("schema") != SCHEMA:
        return {"schema": {"ok": False, "errors": [f"expected {SCHEMA}"]}}
    def guarded(check, *args):
        try:
            return check(*args)
        except (KeyError, TypeError, IndexError, AttributeError) as e:
            return {"ok": False, "errors": [f"malformed manifest: {e!r}"]}
    return {"coverage": guarded(coverage, m), "byte_fidelity": guarded(byte_fidelity, m, blob),
            "shape": guarded(shape, m), "elf_tables": guarded(elf_tables, m, blob)}


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    m = json.loads(Path(sys.argv[1]).read_text())
    report = validate(m, Path(sys.argv[2]).read_bytes())
    json.dump(report, sys.stdout, indent=1, sort_keys=True)
    sys.stdout.write("\n")
    raise SystemExit(0 if all(v["ok"] for v in report.values()) else 1)


if __name__ == "__main__":
    main()

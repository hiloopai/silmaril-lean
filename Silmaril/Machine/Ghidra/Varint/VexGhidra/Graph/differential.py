"""Generate Lean checks from the two digest-verified upstream methods."""

from __future__ import annotations
import ast
import hashlib
import json
import logging
import sys
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace as NS

import networkx

source = Path(sys.argv[1]).read_bytes()
if (
    hashlib.sha256(source).hexdigest()
    != "01d170eae8cc29cd27a8b1b29a260008e5123585d37fee5c3a39cf7864da1745"
):
    raise ValueError("wrong cfg_base.py")
base = next(c for c in ast.parse(source).body if getattr(c, "name", "") == "CFGBase")
methods = [
    m for m in base.body if getattr(m, "name", "") in ("normalize", "_normalize_core")
]
l = logging.getLogger("fixture")


def get_real_address_if_arm(arch, addr):
    return addr & ~1 if arch else addr


class CFGNode:
    def __init__(
        self,
        addr,
        size,
        model=None,
        callstack_key=0,
        instruction_addrs=None,
        function_address=0,
        block_id=0,
        thumb=False,
        sim=False,
    ):
        self.addr, self.size = addr, size
        self.callstack_key = callstack_key
        self.instruction_addrs = instruction_addrs or []
        self.function_address, self.block_id = function_address, block_id
        self.thumb, self.is_simprocedure = thumb, sim
        self.generation = 0


CFGENode = CFGNode
exec(compile(ast.Module(methods, []), "cfg_base.py", "exec"), globals())


class Model:
    def __init__(self, tables):
        self.jump_tables = tables
        self.events = []

    def remove_node(self, key, n):
        assert key == n.block_id
        self.old = n

    def add_node(self, key, p):
        assert key == self.old.block_id
        if not hasattr(p, "origin"):
            p.origin = self.old.origin
            p.generation = self.old.generation + 1
        self.events.append((self.old, p))


def seq(xs):
    return "[" + ",".join(xs) + "]"


def node(n):
    return (
        f"⟨{n.origin},{n.addr},{n.size},{n.callstack_key},{n.instruction_addrs},"
        f"{n.function_address},{n.block_id},{json.dumps(n.thumb)},"
        f"{json.dumps(n.is_simprocedure)},{n.generation}⟩"
    )


def label(data):
    d = data.copy()
    ins = "none"
    if "ins_addr" in d:
        a = d.pop("ins_addr")
        ins = "some none" if a is None else f"some (some {a})"
    kind = "some " + json.dumps(d.pop("jumpkind")) if "jumpkind" in d else "none"
    extra = seq(f"({json.dumps(k)},{json.dumps(v)})" for k, v in d.items())
    return f"⟨{ins},{kind},{extra}⟩"


def tables(d):
    assert all(k == v.addr for k, v in d.items())
    return seq(f"({k},{v.payload})" for k, v in d.items())


def snapshot(x, edges):
    es = seq(f"(({node(a)},{node(b)}),{label(d)})" for a, b, d in edges)
    events = seq(f"({node(a)},{node(b)})" for a, b in x.model.events)
    return (
        f"⟨{seq(map(node,x.graph))},{es},{tables(x.model.jump_tables)},"
        f"{tables(x.indirect_jumps)},{events},{json.dumps(x.normalized)}⟩"
    )


def fixture(name, specs, edges=(), jt=(), ij=(), tag="emulated", arm=False):
    def entries(keys):
        return {k: NS(addr=k, payload=k + 100) for k in keys}

    model = Model(entries(jt))
    x = NS(
        graph=networkx.DiGraph(),
        model=model,
        _model=model,
        normalized=False,
        indirect_jumps=entries(ij),
        project=NS(arch=arm),
        tag="CFG" + tag.capitalize(),
    )
    x._normalize_core = _normalize_core.__get__(x)
    ns = []
    for i, (addr, size, *opts) in enumerate(specs):
        n = CFGNode(
            addr, size, None, *opts, block_id=i, function_address=90 + i, thumb=arm
        )
        n.origin = i
        n.is_simprocedure = size == 0
        ns.append(n)
    x.graph.add_nodes_from(ns)
    initial = [(ns[a], ns[b], d) for a, b, d in edges]
    x.graph.add_edges_from(initial)
    print(f"-- {name}\nprivate def input_{name} : CFG := {snapshot(x,initial)}")
    try:
        normalize(x)
        expected = ".ok " + snapshot(x, x.graph.edges(data=True))
    except IndexError:
        expected = ".error .indexError"
    except ValueError:
        expected = ".error .valueError"
    print(
        f"#guard agrees (normalize input_{name} 32 .{tag} {json.dumps(arm)}) ({expected})"
    )


print(
    """module
import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Thms
public meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Defs
open Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph
#print axioms link
#print axioms removed
#print axioms partition
private def agrees : Except Failure CFG → Except Failure CFG → Bool
  | .error a, .error b => a == b
  | .ok a, .ok b =>
    a.nodes == b.nodes && a.tables == b.tables && a.jumps == b.jumps &&
    a.replacements == b.replacements && a.normalized == b.normalized &&
    a.edges.length == b.edges.length && b.edges.all (fun e => get a.edges e.1 == some e.2)
  | _, _ => false
"""
)
pair = [(10, 10, 0, [10, 12, 15, 18]), (15, 5)]
fixture(
    "edges",
    pair + [(30, 2), (40, 2), (50, 2), (60, 2), (20, 0)],
    [
        (0, 0, dict(ins_addr=19, stmt_idx="7")),
        (2, 0, dict(ins_addr=31)),
        (0, 2, dict(ins_addr=14)),
        (0, 3, dict(ins_addr=15)),
        (1, 3, dict(ins_addr=18)),
        (0, 4, dict(ins_addr=None, jumpkind="Ijk_FakeRet")),
        (0, 5, dict(note="missing")),
    ],
    [10],
    [10, 15],
    tag="fast",
)
fixture(
    "reuse",
    pair + [(10, 5)],
    [(1, 0, dict(ins_addr=18)), (0, 0, dict(ins_addr=19)), (2, 1, dict(note="keep"))],
)
fixture(
    "rounds",
    pair + [(12, 8), (10, 10, 1), (16, 4, 1)],
    [(0, 2, dict(ins_addr=19)), (2, 0, dict(ins_addr=19))],
    [10, 12],
)
chain = [(30, 10), (35, 9), (41, 8)]
fixture("dormant", chain)
fixture("chain", pair + chain)
fixture("nested", pair + [(30, 20), (35, 5)])
fixture("ties", [(10, 10), (10, 10)], jt=[10])
fixture("drop", [(10, 10, 0, [10, 13, 17]), (15, 5)])
fixture("emptyPop", [(10, 10, 0, [17]), (15, 5)])
fixture("badTag", pair, tag="unknown")
fixture("thumb", [(11, 10), (16, 5)], arm=True)
fixture("fallbackPop", pair + [(30, 10, 0, [37]), (35, 9)])

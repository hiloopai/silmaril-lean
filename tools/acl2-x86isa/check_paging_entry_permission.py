#!/usr/bin/env python3
"""Pin the source event identity, arity and closure coverage of PAGING-ENTRY-NO-PAGE-FAULT-P.

This is static evidence only. Without --checkout it checks the recorded events against the
pinned step-closure inventory, the pinned PML4 call site and the Lean operation tables. With
--checkout it rereads the pinned ACL2 8.7 source book and regenerates the event records. It does
not translate, admit or evaluate any event.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closure_dependencies as closure
import check_pml4_walk as walk
from check_status_accessors import same
from inventory import COMMIT, PROJECT

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "corpus/acl2/x86-paging-entry-permission/events.json"
BOOK = f"{PROJECT}/machine/paging.lisp"
TARGET = ("X86ISA", "PAGING-ENTRY-NO-PAGE-FAULT-P")
# The target and the immediate X86ISA callees defined in the same book.
EVENTS = ["PAGING-ENTRY-NO-PAGE-FAULT-P", "PAGING-ENTRY-NO-PAGE-FAULT-P-DID-FAULT?",
          "PAGE-FAULT-ERR-NO", "PAGE-FAULT-EXCEPTION", "PAGE-PRESENT", "PAGE-SIZE",
          "PAGE-READ-WRITE", "PAGE-USER-SUPERVISOR", "PAGE-EXECUTE-DISABLE"]
# Source operators whose presence in an event is recorded as a language feature.
FEATURES = {"B*": "b*", "MBE": "mbe", "THE": "the", "LET": "let", "MV": "mv", "WHEN": "b*-when",
            "PART-SELECT": "part-select", "LOGAND": "logand", "LOGIOR": "logior", "OR": "or",
            "AND": "and", "IF": "if", "NOT": "not", "<": "<", "LIST": "list", "CONS": "cons",
            "MEMBER": "member-type", "UNSIGNED-BYTE": "unsigned-byte-type",
            "SIGNED-BYTE": "signed-byte-type"}
OPTIONS = (":PREPWORK", ":GUARD", ":RETURNS", ":ENABLED", ":INLINE", ":PARENTS", ":SHORT", ":LONG")


class Reader:
    """A reader for the ACL2 surface syntax used in the book: lists, atoms, strings, comments."""

    DELIMITERS = set("()\"';`, \t\r\n")

    def __init__(self, text):
        self.text, self.offset = text, 0

    def skip(self):
        text = self.text
        while self.offset < len(text):
            char = text[self.offset]
            if char.isspace():
                self.offset += 1
            elif char == ";":
                end = text.find("\n", self.offset)
                self.offset = len(text) if end < 0 else end
            elif text.startswith("#|", self.offset):
                depth, self.offset = 1, self.offset + 2
                while depth:
                    if text.startswith("#|", self.offset):
                        depth, self.offset = depth + 1, self.offset + 2
                    elif text.startswith("|#", self.offset):
                        depth, self.offset = depth - 1, self.offset + 2
                    elif self.offset >= len(text):
                        raise ValueError("unterminated block comment")
                    else:
                        self.offset += 1
            else:
                return

    def form(self):
        self.skip()
        text, start = self.text, self.offset
        char = text[start]
        if char == "(":
            self.offset += 1
            items = []
            while True:
                self.skip()
                if self.offset >= len(text):
                    raise ValueError("unbalanced source form")
                if text[self.offset] == ")":
                    self.offset += 1
                    return {"list": items, "start": start, "end": self.offset}
                items.append(self.form())
        if char == ")":
            raise ValueError("unexpected close parenthesis")
        if char == '"':
            self.offset += 1
            while text[self.offset] != '"':
                self.offset += 2 if text[self.offset] == "\\" else 1
            self.offset += 1
            return {"string": text[start + 1:self.offset - 1], "start": start, "end": self.offset}
        for prefix in ("#.", "'", "`", ",@", ","):
            if text.startswith(prefix, start):
                self.offset += len(prefix)
                inner = self.form()
                return {"prefix": prefix, "form": inner, "start": start, "end": inner["end"]}
        if text.startswith("#\\", start):
            self.offset += 3
        while self.offset < len(text) and text[self.offset] not in self.DELIMITERS:
            if text[self.offset] == "|":
                self.offset = text.index("|", self.offset + 1)
            self.offset += 1
        return {"atom": text[start:self.offset].upper(), "start": start, "end": self.offset}

    def forms(self):
        result = []
        while True:
            self.skip()
            if self.offset >= len(self.text):
                return result
            result.append(self.form())


def atom(node):
    return node.get("atom")


def walk_forms(node):
    yield node
    for child in node.get("list", []):
        yield from walk_forms(child)
    if "form" in node:
        yield from walk_forms(node["form"])


def render(node):
    """A canonical text for type specifications and guards."""
    if "atom" in node:
        return node["atom"]
    if "string" in node:
        return json.dumps(node["string"])
    if "prefix" in node:
        return node["prefix"] + render(node["form"])
    return "(" + " ".join(render(child) for child in node["list"]) + ")"


def formal(node):
    if "atom" in node:
        return {"name": node["atom"], "type": None}
    items = node["list"]
    entry = {"name": atom(items[0]), "type": None}
    for index, item in enumerate(items[1:], 1):
        if atom(item) == ":TYPE":
            entry["type"] = render(items[index + 1])
    return entry


def event_record(text, node):
    items = node["list"]
    name, formals = atom(items[1]), [formal(item) for item in items[2]["list"]]
    options = sorted({atom(item) for item in items[3:] if atom(item) in OPTIONS})
    after = items[3:]
    split = next((index for index, item in enumerate(after) if atom(item) == "///"), len(after))
    logical = after[:split]
    body = [item for index, item in enumerate(logical)
            if not (atom(item) or "string" in item)
            and not (index and atom(logical[index - 1]) in OPTIONS)]
    features = set()
    for item in body:
        for sub in walk_forms(item):
            head = sub.get("list", [{}])[0] if sub.get("list") else {}
            if atom(head) in FEATURES:
                features.add(FEATURES[atom(head)])
            if sub.get("prefix") == "#.":
                features.add("read-time-eval")
    for entry in formals:
        if entry["type"] and "#." in entry["type"]:
            features.add("read-time-eval")
        if entry["type"]:
            for key, label in FEATURES.items():
                if entry["type"].startswith(f"({key} "):
                    features.add(label)
    guards = [render(after[index + 1]) for index, item in enumerate(logical) if atom(item) == ":GUARD"]
    returns = [render(after[index + 1]) for index, item in enumerate(logical) if atom(item) == ":RETURNS"]
    first = text.count("\n", 0, node["start"]) + 1
    last = text.count("\n", 0, node["end"]) + 1
    recursive = any(atom((sub.get("list") or [{}])[0]) == name for item in body for sub in walk_forms(item))
    return {"name": name, "macro": atom(items[0]), "lines": [first, last], "recursive": recursive,
            "text_sha256": sha256(text[node["start"]:node["end"]].encode()).hexdigest(),
            "arity": len(formals), "formals": formals, "options": options,
            "guard": guards, "returns": returns, "post_events": split < len(after),
            "body_forms": len(body), "body_features": sorted(features)}


def from_book(path):
    data = path.read_bytes()
    text = data.decode("utf-8")
    found = {}
    for top in Reader(text).forms():
        for node in walk_forms(top):
            items = node.get("list")
            if items and atom(items[0]) == "DEFINE" and len(items) > 2 and atom(items[1]) in EVENTS:
                if atom(items[1]) in found:
                    raise ValueError(f"duplicate event {atom(items[1])}")
                found[atom(items[1])] = event_record(text, node)
    same(sorted(found), sorted(EVENTS), "located paging events")
    return {"book": BOOK, "book_sha256": sha256(data).hexdigest(),
            "events": [found[name] for name in EVENTS]}


def name(symbol):
    return tuple(symbol[1:])


def closure_coverage(graph):
    rows = {name(row["id"]): row for row in graph["declarations"]}
    seen, pending = set(), [TARGET]
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        seen.add(node)
        for callee, _arity in rows[node].get("calls") or []:
            pending.append(name(callee))
    categories = {}
    for node in seen:
        key = closure.node_category(rows[node])
        categories[key] = categories.get(key, 0) + 1
    recursive = sorted("::".join(node) for node in seen if rows[node]["recursive_clique"])
    stobj = sorted("::".join(node) for node in seen
                   if any(entry != ["symbol", "COMMON-LISP", "NIL"] for entry in rows[node].get("stobjs_out") or []))
    return {"declarations": len(seen), "categories": dict(sorted(categories.items())),
            "self_recursive": recursive, "stobj_returning": stobj}


def call_site(document):
    _sig, body = document["parent"]
    for node in walk_json(body):
        if isinstance(node, list) and node and node[0] == ["symbol", *TARGET]:
            return node[1:]
    raise ValueError("missing PML4 permission call site")


def walk_json(node):
    yield node
    if isinstance(node, list):
        for child in node:
            yield from walk_json(child)


def term_text(node):
    if node and node[0] == ["symbol", "COMMON-LISP", "QUOTE"]:
        return f"'{node[1]}"
    return "::".join(node[1:])


def check(record, graph, document):
    same(record["acl2_commit"], COMMIT, "ACL2 commit")
    same(record["acl2_tree"], graph["acl2_tree"], "ACL2 tree")
    rows = {name(row["id"]): row for row in graph["declarations"]}
    events = {event["name"]: event for event in record["events"]}
    same(list(events), EVENTS, "event order")
    for event in record["events"]:
        row = rows[("X86ISA", event["name"])]
        same(event["arity"], row["arity"], f"{event['name']} arity")
        stobjs = ["X86" if item[1:] == ["X86ISA", "X86"] else None for item in row["stobjs_in"]]
        formals = ["X86" if entry["name"] == "X86" else None for entry in event["formals"]]
        same(formals, stobjs, f"{event['name']} stobj formal")
        same(event["recursive"], bool(row["recursive_clique"]), f"{event['name']} recursion")
    root = rows[TARGET]
    calls = sorted("::".join(callee[1:]) + f"/{arity}" for callee, arity in root["calls"])
    same(sorted(entry["call"] for entry in record["immediate_calls"]), calls, "immediate calls")
    in_book = {f"X86ISA::{event}" for event in EVENTS[1:]}
    same({entry["call"].split("/")[0] for entry in record["immediate_calls"] if entry["event"] == BOOK},
         in_book, "immediate calls defined in the book")
    for entry in record["immediate_calls"]:
        support = entry["lean"]
        if support:
            text = (ROOT / support["file"]).read_text(encoding="utf-8")
            if f"theorem {support['theorem']} " not in text:
                raise ValueError(f"missing Lean support {support['theorem']} for {entry['call']}")
    same(record["closure"], closure_coverage(graph), "transitive closure coverage")
    actuals = [term_text(actual) for actual in call_site(document)]
    names = [entry["name"] for entry in events["PAGING-ENTRY-NO-PAGE-FAULT-P"]["formals"]]
    same(record["pml4_call_site"], [[formal, actual] for formal, actual in zip(names, actuals, strict=True)],
         "pinned PML4 call site")
    operations = (ROOT / "Silmaril/Logic/ACL2/X86Run/WithStep/Pml4EntryFields/Check.lean").read_text()
    if '(⟨"X86ISA", "PAGING-ENTRY-NO-PAGE-FAULT-P"⟩, ⟨15, check⟩)' not in operations:
        raise ValueError("the Lean operation table does not declare the supplied 15-argument call")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="an ACL2 checkout at the pinned commit")
    parser.add_argument("--write", action="store_true", help="rewrite the source fields from --checkout")
    args = parser.parse_args()
    if args.write and not args.checkout:
        parser.error("--write requires --checkout")
    try:
        record = json.loads(FIXTURE.read_text(encoding="utf-8"))
        if args.checkout:
            source = from_book(args.checkout / "books" / BOOK)
            if args.write:
                record.update(source)
                FIXTURE.write_text(json.dumps(record, indent=1) + "\n", encoding="utf-8")
            else:
                same({key: record[key] for key in source}, source, "source events")
        graph = closure.read_graph(closure.FIXTURE.read_bytes())
        check(record, graph, walk.read_pinned(walk.FIXTURE.read_bytes()))
    except (IndexError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()

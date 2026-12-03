#!/usr/bin/env python3
"""Token-partition manifests for JSON, JSONC and JSON Lines bytes.

This is an untrusted producer. It writes a manifest that lists the byte spans of every
token, including whitespace, comments and JSON Lines line ends, and optional CST rows over
those tokens. Lean checks the manifest against the proven reader
`Silmaril.Formats.JsonWire.parseCst?`. The lexer and parser here only decide what to emit.

The checks of a manifest stay separate:

* coverage: the primary tokens are ordered, positive-width and gap-free over `[0, length)`;
* byte fidelity: the input identity matches, and any inline token bytes equal the slice;
* shape: CST rows form a forest over contiguous token ranges with consistent spans;
* grammar: not decided here. See docs/projects/json-partition.md.

Standard library only. Run `json_partition.py --help` for the commands.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

SCHEMA = "silmaril.token-manifest"
VERSION = 0
FORMATS = ("json", "jsonc", "jsonl")
MAX_TAG_BYTES = 256
MAX_METADATA_BYTES = 4096

# JsonWire.TokenKind constructor names, plus `lineEnd` for a JSON Lines delimiter.
KINDS = ("whitespace", "comment", "string", "number", "literal", "arrayOpen", "arrayClose",
         "objectOpen", "objectClose", "comma", "colon", "lineEnd")
PUNCT = {ord("["): "arrayOpen", ord("]"): "arrayClose", ord("{"): "objectOpen",
         ord("}"): "objectClose", ord(","): "comma", ord(":"): "colon"}
WHITE = b" \t\r\n"
NUMBER = re.compile(rb"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?\Z")
ESCAPES = b'"\\/bfnrt'
HEX = b"0123456789abcdefABCDEF"


class InputError(ValueError):
    """The input is not in the requested format. The generator emits no manifest."""

    def __init__(self, offset: int, message: str) -> None:
        super().__init__(f"byte {offset}: {message}")
        self.offset = offset


@dataclass
class Token:
    offset: int
    length: int
    kind: str


@dataclass
class Node:
    kind: str
    first: int
    count: int
    children: list["Node"]
    tag: dict | None = None


# ---------------------------------------------------------------------------- lexer


def _delimiter(byte: int, dialect: str) -> bool:
    return byte in WHITE or byte in PUNCT or (dialect != "json" and byte == ord("/"))


def _string_end(data: bytes, start: int, stop: int) -> int:
    """The offset after the closing quote of the string opening at `start`."""
    i = start + 1
    while i < stop:
        byte = data[i]
        if byte == ord('"'):
            return i + 1
        if byte < 0x20:
            raise InputError(i, "unescaped control byte in string")
        if byte == ord("\\"):
            if i + 1 >= stop:
                break
            escape = data[i + 1]
            if escape == ord("u"):
                digits = data[i + 2:i + 6]
                if len(digits) != 4 or any(d not in HEX for d in digits) or i + 6 > stop:
                    raise InputError(i, "bad \\u escape")
                i += 6
                continue
            if escape not in ESCAPES:
                raise InputError(i, "bad escape")
            i += 2
            continue
        i += 1
    raise InputError(start, "unterminated string")


def lex(data: bytes, start: int, stop: int, dialect: str) -> list[Token]:
    """Tokens of `data[start:stop]` with absolute offsets. Whitespace runs are maximal and a
    line comment stops before its line end, as in `JsonWire.Internal.step`."""
    tokens: list[Token] = []
    i = start
    while i < stop:
        byte = data[i]
        if byte in WHITE:
            j = i
            while j < stop and data[j] in WHITE:
                j += 1
            kind = "whitespace"
        elif dialect == "jsonc" and data[i:i + 2] == b"//" and i + 2 <= stop:
            j = i + 2
            while j < stop and data[j] not in b"\r\n":
                j += 1
            kind = "comment"
        elif dialect == "jsonc" and data[i:i + 2] == b"/*" and i + 2 <= stop:
            end = data.find(b"*/", i + 2, stop)
            if end < 0:
                raise InputError(i, "unterminated block comment")
            j, kind = end + 2, "comment"
        elif byte == ord('"'):
            j, kind = _string_end(data, i, stop), "string"
        elif byte in PUNCT:
            j, kind = i + 1, PUNCT[byte]
        else:
            j = i
            while j < stop and not _delimiter(data[j], dialect):
                j += 1
            word = data[i:j]
            if word in (b"true", b"false", b"null"):
                kind = "literal"
            elif word[:1] in b"0123456789-+." and NUMBER.match(word):
                kind = "number"
            else:
                raise InputError(i, f"bad token {word[:16]!r}")
        tokens.append(Token(i, j - i, kind))
        i = j
    return tokens


# ---------------------------------------------------------------------------- parser

TRIVIA = ("whitespace", "comment")


class _Parser:
    def __init__(self, tokens: list[Token], base: int, data: bytes) -> None:
        self.tokens, self.base, self.data = tokens, base, data
        self.i = 0

    def skip(self) -> None:
        while self.i < len(self.tokens) and self.tokens[self.i].kind in TRIVIA:
            self.i += 1

    def peek(self) -> Token:
        self.skip()
        if self.i >= len(self.tokens):
            end = self.tokens[-1].offset + self.tokens[-1].length if self.tokens else 0
            raise InputError(end, "unexpected end of input")
        return self.tokens[self.i]

    def expect(self, kind: str) -> int:
        token = self.peek()
        if token.kind != kind:
            raise InputError(token.offset, f"expected {kind}, found {token.kind}")
        self.i += 1
        return self.i - 1

    def value(self) -> Node:
        token = self.peek()
        first = self.i
        if token.kind in ("string", "number", "literal"):
            self.i += 1
            return Node(token.kind, first, 1, [])
        if token.kind not in ("objectOpen", "arrayOpen"):
            raise InputError(token.offset, f"expected a value, found {token.kind}")
        closing = "objectClose" if token.kind == "objectOpen" else "arrayClose"
        self.i += 1
        children: list[Node] = []
        if self.peek().kind != closing:
            while True:
                children.append(self.member() if closing == "objectClose" else self.value())
                if self.peek().kind == closing:
                    break
                self.expect("comma")
        self.expect(closing)
        kind = "object" if closing == "objectClose" else "array"
        return Node(kind, first, self.i - first, children)

    def member(self) -> Node:
        first = self.expect("string")
        key = self.tokens[first]
        self.expect("colon")
        value = self.value()
        raw = self.data[key.offset + 1:key.offset + key.length - 1]
        tag = {"key": raw[:64].decode("utf-8", "replace")}
        return Node("member", first, self.i - first, [value], tag)

    def document(self, kind: str) -> Node:
        root = self.value()
        self.skip()
        if self.i != len(self.tokens):
            raise InputError(self.tokens[self.i].offset, "trailing content")
        return Node(kind, 0, len(self.tokens), [root])


def _shift(node: Node, by: int) -> Node:
    return Node(node.kind, node.first + by, node.count, [_shift(c, by) for c in node.children],
                node.tag)


# ---------------------------------------------------------------------------- manifests


def _decode_utf8(data: bytes) -> None:
    try:
        data.decode("utf-8", "strict")
    except UnicodeDecodeError as error:
        raise InputError(error.start, "invalid UTF-8") from None


def tokenize(data: bytes, fmt: str) -> tuple[list[Token], Node]:
    """The primary token partition and the CST root of `data` in format `fmt`."""
    if fmt not in FORMATS:
        raise ValueError(f"unknown format {fmt}")
    _decode_utf8(data)
    if fmt != "jsonl":
        tokens = lex(data, 0, len(data), fmt)
        return tokens, _Parser(tokens, 0, data).document("document")
    tokens: list[Token] = []
    lines: list[Node] = []
    start = 0
    while start < len(data):
        newline = data.find(b"\n", start)
        stop = len(data) if newline < 0 else newline + 1
        content_stop = stop if newline < 0 else (newline - 1 if newline > start and
                                                 data[newline - 1] == ord("\r") else newline)
        first = len(tokens)
        content = lex(data, start, content_stop, "json")
        tokens.extend(content)
        children: list[Node] = []
        if any(t.kind not in TRIVIA for t in content):
            record = _Parser(content, start, data).document("record")
            children.append(_shift(record, first))
            kind = "line"
        else:
            kind = "blankLine"
        if content_stop < stop:
            tokens.append(Token(content_stop, stop - content_stop, "lineEnd"))
        lines.append(Node(kind, first, len(tokens) - first, children,
                          {"line": len(lines), "terminator": data[content_stop:stop].decode()}))
        start = stop
    return tokens, Node("document", 0, len(tokens), lines)


def _content_key(data: bytes, tokens: list[Token], node: Node) -> str:
    """A cache key for the node's relative content. Equal keys are not an equality proof."""
    if node.count == 0:
        return hashlib.sha256(node.kind.encode()).hexdigest()[:32]
    origin = tokens[node.first].offset
    end = tokens[node.first + node.count - 1]
    digest = hashlib.sha256()
    digest.update(node.kind.encode() + b"\0")
    for token in tokens[node.first:node.first + node.count]:
        digest.update(f"{token.offset - origin}:{token.length}:{token.kind};".encode())
    digest.update(data[origin:end.offset + end.length])
    return digest.hexdigest()[:32]


def _rows(data: bytes, tokens: list[Token], root: Node) -> list[dict]:
    rows: list[dict] = []

    def visit(node: Node, parent: int | None, order: int, parent_offset: int) -> None:
        offset = tokens[node.first].offset if node.count else parent_offset
        last = tokens[node.first + node.count - 1] if node.count else None
        length = last.offset + last.length - offset if last else 0
        row = {"id": len(rows), "kind": node.kind, "parent": parent, "order": order,
               "first_token": node.first, "token_count": node.count, "offset": offset,
               "length": length, "rel_offset": offset - parent_offset,
               "content_key": _content_key(data, tokens, node)}
        if node.tag is not None:
            row["tag"] = node.tag
        rows.append(row)
        for index, child in enumerate(node.children):
            visit(child, row["id"], index, offset)

    visit(root, None, 0, 0)
    return rows


def build(data: bytes, fmt: str, name: str, *, inline_bytes: bool = False,
          views: bool = True) -> dict:
    tokens, root = tokenize(data, fmt)
    rows = []
    for index, token in enumerate(tokens):
        row = {"id": index, "offset": token.offset, "length": token.length, "kind": token.kind}
        if inline_bytes:
            row["hex"] = data[token.offset:token.offset + token.length].hex()
        rows.append(row)
    nodes = _rows(data, tokens, root)
    manifest = {"schema": SCHEMA, "version": VERSION,
                "input": {"name": name, "format": fmt, "length": len(data),
                          "sha256": hashlib.sha256(data).hexdigest()},
                "tokens": rows, "nodes": nodes}
    if views:
        # Secondary views: every node's span, plus the content of each JSON Lines line.
        # They may overlap one another and do not partition anything.
        manifest["views"] = [{"id": i, "name": f"node:{n['id']}:{n['kind']}",
                              "offset": n["offset"], "length": n["length"]}
                             for i, n in enumerate(nodes) if n["kind"] in ("record", "object")]
    return manifest


# ---------------------------------------------------------------------------- checks


def _check_input(manifest: dict, data: bytes) -> list[str]:
    errors = []
    meta = manifest.get("input", {})
    if meta.get("length") != len(data):
        errors.append(f"input length {meta.get('length')} != {len(data)}")
    if meta.get("sha256") != hashlib.sha256(data).hexdigest():
        errors.append("input sha256 mismatch")
    return errors


def check_coverage(manifest: dict) -> list[str]:
    """Ordered, positive-width, gap-free token spans covering `[0, input.length)`."""
    errors = []
    cursor = 0
    for index, token in enumerate(manifest.get("tokens", [])):
        if token.get("id") != index:
            errors.append(f"token {index}: id {token.get('id')} out of order")
        offset, length = token.get("offset"), token.get("length")
        if not isinstance(offset, int) or not isinstance(length, int) or length <= 0:
            errors.append(f"token {index}: offset/length must be integers with length > 0")
            continue
        if token.get("kind") not in KINDS:
            errors.append(f"token {index}: unknown kind {token.get('kind')!r}")
        if offset > cursor:
            errors.append(f"token {index}: gap [{cursor}, {offset})")
        elif offset < cursor:
            errors.append(f"token {index}: overlaps previous token at {offset} < {cursor}")
        cursor = offset + length
    if cursor != manifest.get("input", {}).get("length"):
        errors.append(f"tokens end at {cursor}, input length is "
                      f"{manifest.get('input', {}).get('length')}")
    return errors


def check_fidelity(manifest: dict, data: bytes) -> list[str]:
    """The input identity, and inline token bytes where present, match the supplied bytes."""
    errors = _check_input(manifest, data)
    for token in manifest.get("tokens", []):
        if "hex" in token:
            actual = data[token["offset"]:token["offset"] + token["length"]].hex()
            if token["hex"] != actual:
                errors.append(f"token {token['id']}: inline bytes differ from the input slice")
    return errors


def check_shape(manifest: dict) -> list[str]:
    """CST rows form a forest of contiguous token ranges with consistent byte spans."""
    errors = []
    tokens = manifest.get("tokens", [])
    nodes = manifest.get("nodes", [])
    by_id = {}
    for index, node in enumerate(nodes):
        if node.get("id") != index:
            errors.append(f"node {index}: id {node.get('id')} out of order")
        by_id[node.get("id")] = node
        tag = node.get("tag")
        if tag is not None and len(json.dumps(tag, separators=(",", ":")).encode()) > MAX_TAG_BYTES:
            errors.append(f"node {index}: tag exceeds {MAX_TAG_BYTES} bytes")
    children: dict[int | None, list[dict]] = {}
    for node in nodes:
        children.setdefault(node.get("parent"), []).append(node)
        if node.get("parent") is not None and node.get("parent") not in by_id:
            errors.append(f"node {node.get('id')}: missing parent {node.get('parent')}")
    if len(children.get(None, [])) != 1:
        errors.append("expected exactly one root row")
    for node in nodes:
        seen, cursor = set(), node
        while cursor is not None and cursor.get("parent") is not None:
            if cursor["id"] in seen:
                errors.append(f"node {node['id']}: parent cycle")
                break
            seen.add(cursor["id"])
            cursor = by_id.get(cursor["parent"])
        first, count = node.get("first_token"), node.get("token_count")
        if not (isinstance(first, int) and isinstance(count, int) and first >= 0 and count >= 0
                and first + count <= len(tokens)):
            errors.append(f"node {node.get('id')}: token range out of bounds")
            continue
        if count:
            start = tokens[first]["offset"]
            last = tokens[first + count - 1]
            if node.get("offset") != start or node.get("length") != last["offset"] + last["length"] - start:
                errors.append(f"node {node['id']}: byte span disagrees with its tokens")
        parent = by_id.get(node.get("parent"))
        if parent is not None and node.get("rel_offset") != node.get("offset", 0) - parent.get("offset", 0):
            errors.append(f"node {node['id']}: rel_offset is not offset - parent.offset")
    for parent_id, group in children.items():
        group = sorted(group, key=lambda n: n.get("order", -1))
        if [n.get("order") for n in group] != list(range(len(group))):
            errors.append(f"children of {parent_id}: orders are not 0..{len(group) - 1}")
        parent = by_id.get(parent_id)
        cursor = parent["first_token"] if parent else 0
        for child in group:
            if parent is None:
                continue
            if child.get("first_token", -1) < cursor:
                errors.append(f"node {child['id']}: overlaps or precedes an earlier sibling")
            cursor = child.get("first_token", 0) + child.get("token_count", 0)
            if cursor > parent["first_token"] + parent["token_count"]:
                errors.append(f"node {child['id']}: extends past its parent")
    return errors


def check_views(manifest: dict) -> list[str]:
    length = manifest.get("input", {}).get("length", 0)
    return [f"view {v.get('id')}: out of bounds" for v in manifest.get("views", [])
            if not (0 <= v.get("offset", -1) and 0 <= v.get("length", -1)
                    and v["offset"] + v["length"] <= length)]


def check_metadata(manifest: dict) -> list[str]:
    metadata = manifest.get("metadata")
    if metadata is None:
        return []
    size = len(json.dumps(metadata, separators=(",", ":")).encode())
    return [f"metadata is {size} bytes, limit {MAX_METADATA_BYTES}"] if size > MAX_METADATA_BYTES else []


def check(manifest: dict, data: bytes) -> dict:
    """Run every untrusted check separately. Grammar validity is left to Lean."""
    header = []
    if manifest.get("schema") != SCHEMA or manifest.get("version") != VERSION:
        header.append("unsupported schema or version")
    return {"schema": header, "coverage": check_coverage(manifest),
            "fidelity": check_fidelity(manifest, data), "shape": check_shape(manifest),
            "views": check_views(manifest), "metadata": check_metadata(manifest),
            "grammar": "not checked here; see Silmaril.Formats.JsonWire.parseCst?"}


def ok(report: dict) -> bool:
    return not any(v for k, v in report.items() if k != "grammar")


# ---------------------------------------------------------------------------- pages


def page_map(manifest: dict, page_size: int, *, inline: bool = False) -> dict:
    """Pages touched by each token. A straddler spans a page boundary. Cut facts give, for
    each interior page boundary, the token containing it and the cut offset in that token."""
    if page_size <= 0 or page_size & (page_size - 1):
        raise ValueError("page size must be a positive power of two")
    tokens = manifest["tokens"]
    length = manifest["input"]["length"]
    straddlers, cuts = [], []
    index = 0
    for boundary in range(page_size, length, page_size):
        while tokens[index]["offset"] + tokens[index]["length"] <= boundary:
            index += 1
        token = tokens[index]
        if token["offset"] < boundary:
            cuts.append({"boundary": boundary, "token": token["id"],
                         "cut": boundary - token["offset"]})
    seen = set()
    for cut in cuts:
        if cut["token"] not in seen:
            seen.add(cut["token"])
            token = tokens[cut["token"]]
            straddlers.append({"token": token["id"], "first_page": token["offset"] // page_size,
                               "last_page": (token["offset"] + token["length"] - 1) // page_size})
    result = {"page_size": page_size, "pages": -(-length // page_size),
              "straddlers": straddlers}
    if inline:
        result["tokens"] = [dict(t, pages=[t["offset"] // page_size,
                                           (t["offset"] + t["length"] - 1) // page_size])
                            if t["id"] in seen else t for t in tokens]
    else:
        result["cuts"] = cuts
    return result


# ---------------------------------------------------------------------------- packing

LEAN_TOKEN = re.compile(r"0x[0-9a-fA-F]+|[0-9]+|[A-Za-z_][A-Za-z_0-9.']*|:=|[^\sA-Za-z_0-9]")


def lean_token_proxy(source: str) -> int:
    """A documented proxy for Lean lexical tokens: numerals, dotted identifiers, `:=` and
    single punctuation characters each count once. Whitespace and comments count zero."""
    source = re.sub(r"--[^\n]*", "", source)
    return len(LEAN_TOKEN.findall(source))


def pack(data: bytes, manifest: dict, budget: int, *, name: str = "leaves") -> tuple[str, list]:
    """Group consecutive tokens into `KBytes` leaves of at most `budget` bytes, cutting only at
    token boundaries. A token longer than the budget is a leaf of its own. Returns the Lean
    source of the leaf list and the leaf spans."""
    spans: list[tuple[int, int]] = []
    start = stop = 0
    for token in manifest["tokens"]:
        end = token["offset"] + token["length"]
        if stop > start and end - start > budget:
            spans.append((start, stop))
            start = stop
        stop = end
    if stop > start:
        spans.append((start, stop))
    lines = [f"def {name} : List KBytes := ["]
    for i, (a, b) in enumerate(spans):
        value = int.from_bytes(data[a:b], "little")
        sep = "," if i + 1 < len(spans) else ""
        lines.append(f"  .leaf {b - a} 0x{value:x}{sep}")
    lines.append("]")
    return "\n".join(lines) + "\n", spans


def pack_metrics(data: bytes, manifest: dict, budgets: list[int], max_bytes: int) -> list[dict]:
    rows = []
    for budget in budgets:
        source, spans = pack(data, manifest, budget)
        digits = sum(len(m) - 2 for m in re.findall(r"0x[0-9a-f]+", source))
        row = {"budget_bytes": budget, "leaves": len(spans), "source_tokens": len(manifest["tokens"]),
               "lean_token_proxy": lean_token_proxy(source), "literal_digits": digits,
               "literal_bytes": len(data), "lean_source_bytes": len(source.encode()),
               "max_leaf_bytes": max((b - a for a, b in spans), default=0)}
        row["within_limit"] = row["lean_source_bytes"] <= max_bytes
        rows.append(row)
    return rows


# ---------------------------------------------------------------------------- reuse


def reuse(old: dict, new: dict) -> dict:
    """Nodes of `new` whose content key occurs in `old`. A reused definition needs only a new
    placement fact when its absolute offset changed. Keys select candidates; Lean decides."""
    index: dict[str, dict] = {}
    for node in old["nodes"]:
        index.setdefault(node["content_key"], node)
    same, moved, fresh = [], [], []
    for node in new["nodes"]:
        match = index.get(node["content_key"])
        if match is None:
            fresh.append(node["id"])
        elif match["offset"] == node["offset"]:
            same.append(node["id"])
        else:
            moved.append({"node": node["id"], "old": match["id"], "old_offset": match["offset"],
                          "new_offset": node["offset"]})
    return {"nodes": len(new["nodes"]), "reused_in_place": same, "reused_moved": moved,
            "new": fresh}


# ---------------------------------------------------------------------------- Lean data

BEGIN, END = "-- BEGIN GENERATED", "-- END GENERATED"


def lean_tokens(manifest: dict) -> str:
    items = [f"(.{t['kind']}, {t['offset']}, {t['offset'] + t['length']})"
             for t in manifest["tokens"]]
    return "[" + ",\n   ".join(", ".join(items[i:i + 4]) for i in range(0, len(items), 4)) + "]"


def splice(text: str, label: str, body: str) -> str:
    """Replace the block between `BEGIN label` and `END label` markers."""
    begin, end = f"{BEGIN} {label}\n", f"{END} {label}"
    head, sep, rest = text.partition(begin)
    if not sep:
        raise ValueError(f"missing marker {begin.strip()}")
    _, sep, tail = rest.partition(end)
    if not sep:
        raise ValueError(f"missing marker {end}")
    return head + begin + body + end + tail


# ---------------------------------------------------------------------------- samples


def sample_jsonl(seed: int, size: int) -> bytes:
    """Deterministic JSON Lines of about `size` bytes: LF and CRLF delimiters, escaped and
    multibyte strings, nested values, and a final line without a terminator."""
    import random
    rng = random.Random(seed)
    words = ["alpha", "café", "naïve", "猫", "😀", "line\\nbreak", "quote\\\"d", "tab\\t",
             "\\u00e9", "\\ud83d\\ude00", "zero", "Ωmega", "slash\\/"]
    out = bytearray()
    index = 0
    while len(out) < size:
        text = " ".join(rng.choice(words) for _ in range(rng.randint(1, 30)))
        record = (f'{{"id":{index}, "text":"{text}", "n":[{rng.randint(-999, 999)}, '
                  f'{rng.randint(0, 99)}.{rng.randint(0, 99)}e{rng.randint(-3, 3)}], '
                  f'"ok":{rng.choice(["true", "false", "null"])}}}')
        if rng.random() < 0.25:
            record = " " + record + "\t"
        out += record.encode()
        out += b"\r\n" if rng.random() < 0.5 else b"\n"
        index += 1
    return bytes(out.rstrip(b"\r\n"))


# ---------------------------------------------------------------------------- Lean emission

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = Path(__file__).resolve().parent / "fixtures"
FORMATS_EXAMPLES = ROOT / "Silmaril/Formats/JsonWire/Manifest/Examples.lean"
HDD_EXAMPLES = ROOT / "Silmaril/Machine/HDD/JsonManifest/Examples.lean"
PAGES_SEED, PAGES_SIZE, PAGE_LOG = 7, 1200, 9


def lean_string(data: bytes) -> str:
    escapes = {"\\": "\\\\", '"': '\\"', "\r": "\\r", "\n": "\\n", "\t": "\\t"}
    return '"' + "".join(escapes.get(c, c) for c in data.decode("utf-8")) + '"'


def _rows_by_line(manifest: dict) -> list[str]:
    """One `⟨start, contentStop, stop, rows⟩` per JSON Lines line."""
    nodes, tokens = manifest["nodes"], manifest["tokens"]
    out = []
    for line in (n for n in nodes if n["parent"] == 0):
        group = tokens[line["first_token"]:line["first_token"] + line["token_count"]]
        content = [t for t in group if t["kind"] != "lineEnd"]
        stop = line["offset"] + line["length"]
        content_stop = group[-1]["offset"] if group[-1]["kind"] == "lineEnd" else stop
        out.append(f"⟨{line['offset']}, {content_stop}, {stop},\n    "
                   f"{lean_tokens({'tokens': content})}⟩")
    return out


def lean_formats_blocks() -> dict[str, str]:
    blocks = {}
    for label, name, fmt in (("json", "tinyJson", "json"), ("jsonc", "tinyJsonc", "jsonc")):
        data = (FIXTURES / f"tiny.{fmt}").read_bytes()
        manifest = build(data, fmt, f"tiny.{fmt}")
        blocks[label] = (f"def {name} : Bytes := ⟨{lean_string(data)}.toUTF8⟩\n\n"
                         f"def {name}Rows : List Row :=\n  {lean_tokens(manifest)}\n")
    data = (FIXTURES / "tiny.jsonl").read_bytes()
    lines = _rows_by_line(build(data, "jsonl", "tiny.jsonl"))
    blocks["jsonl"] = (f"def tinyJsonl : Bytes := ⟨{lean_string(data)}.toUTF8⟩\n\n"
                       "def tinyJsonlLines : List Line := [\n  " + ",\n  ".join(lines) + "]\n")
    # The edit: the largest subtree of the original that moved in the edited document.
    old_data, new_data = (FIXTURES / "tiny.json").read_bytes(), (FIXTURES / "tiny-edit.json").read_bytes()
    old, new = build(old_data, "json", "tiny.json"), build(new_data, "json", "tiny-edit.json")
    moved = max(reuse(old, new)["reused_moved"],
                key=lambda m: new["nodes"][m["node"]]["length"])
    old_node, new_node = old["nodes"][moved["old"]], new["nodes"][moved["node"]]
    content = old["tokens"][old_node["first_token"]:old_node["first_token"] + old_node["token_count"]]
    items = [f"(.{t['kind']}, ⟨{t['offset'] - old_node['offset']}, {t['length']}⟩)" for t in content]
    relative = ",\n   ".join(", ".join(items[i:i + 4]) for i in range(0, len(items), 4))
    blocks["edit"] = (
        f"def tinyEdit : Bytes := ⟨{lean_string(new_data)}.toUTF8⟩\n\n"
        f"/-- `{old_node['kind']}` content with spans relative to its own start. -/\n"
        f"def subtree : List (TokenKind × Span.Relative) :=\n  [{relative}]\n\n"
        f"/-- Placements: (first token, absolute span) in the original and the edit. -/\n"
        f"def before : Nat × Span.Absolute := ({old_node['first_token']}, "
        f"⟨{old_node['offset']}, {old_node['length']}⟩)\n"
        f"def after : Nat × Span.Absolute := ({new_node['first_token']}, "
        f"⟨{new_node['offset']}, {new_node['length']}⟩)\n")
    # One `KBytes` leaf per primary token of `tiny.json`, a rope in CST order and a
    # balanced index over the same leaf definitions.
    tokens, root = tokenize(old_data, "json")
    leaves = [f"def leaf{i} : KBytes := .leaf {t.length} "
              f"0x{int.from_bytes(old_data[t.offset:t.offset + t.length], 'little'):x}"
              for i, t in enumerate(tokens)]

    def rope(first: int, count: int, children: list[Node]) -> str:
        parts, cursor = [], first
        for child in children:
            parts += [f"leaf{i}" for i in range(cursor, child.first)]
            parts.append(rope(child.first, child.count, child.children))
            cursor = child.first + child.count
        parts += [f"leaf{i}" for i in range(cursor, first + count)]
        return parts[0] if len(parts) == 1 else "(" + " ++ ".join(parts) + ")"

    def balanced(names: list[str]) -> str:
        if len(names) == 1:
            return names[0]
        half = 1 << ((len(names) - 1).bit_length() - 1)
        return f"({balanced(names[:half])} ++ {balanced(names[half:])})"

    blocks["kbytes"] = ("\n".join(leaves) + "\n\n"
                        f"/-- Concatenation in CST order: one `++` group per node. -/\n"
                        f"def cstRope : KBytes :=\n  {rope(0, len(tokens), root.children)}\n\n"
                        f"/-- A left-balanced index over the same leaves. -/\n"
                        f"def balancedRope : KBytes :=\n  "
                        f"{balanced([f'leaf{i}' for i in range(len(tokens))])}\n")
    return blocks


def lean_hdd_blocks() -> dict[str, str]:
    data = sample_jsonl(PAGES_SEED, PAGES_SIZE)
    page = 1 << PAGE_LOG
    manifest = build(data, "jsonl", "pages.jsonl")
    pages = [data[i:i + page] for i in range(0, len(data), page)]
    height = max(0, (len(pages) - 1).bit_length())
    names = [f"page{i}" for i in range(len(pages))] + [".zero"] * ((1 << height) - len(pages))

    def tree(items: list[str]) -> str:
        if len(items) == 1:
            return items[0] if items[0] == ".zero" else f"(.leaf {items[0]})"
        half = len(items) // 2
        return f"(.branch {tree(items[:half])} {tree(items[half:])})"

    sectors = "\n".join(f"def page{i} : Sector {PAGE_LOG} :=\n  PackedNat.ofNatLt "
                        f"0x{int.from_bytes(p, 'little'):x} (by decide +kernel)"
                        for i, p in enumerate(pages))
    cuts = page_map(manifest, page)["cuts"]
    tokens = manifest["tokens"]
    sidecar = ", ".join(f"⟨{c['boundary']}, {tokens[c['token']]['offset']}, "
                        f"{tokens[c['token']]['length']}, {c['cut']}⟩" for c in cuts)
    lines = _rows_by_line(manifest)
    return {"pages": (f"/-- {len(data)} bytes of `sample_jsonl({PAGES_SEED}, {PAGES_SIZE})`. -/\n"
                      f"def source : Bytes := ⟨{lean_string(data)}.toUTF8⟩\n\n{sectors}\n\n"
                      f"def image : File {PAGE_LOG} :=\n  ⟨{height}, {len(data)}, "
                      f"{tree(names)}, by decide⟩\n\n"
                      f"/-- Sidecar cut facts: boundary, token start, token length, cut. -/\n"
                      f"def cuts : List Cut := [{sidecar}]\n\n"
                      "def lines : List Line := [\n  " + ",\n  ".join(lines) + "]\n")}


def lean_files() -> dict[Path, dict[str, str]]:
    return {FORMATS_EXAMPLES: lean_formats_blocks(), HDD_EXAMPLES: lean_hdd_blocks()}


def emit_lean(check_only: bool) -> list[Path]:
    """Splice the generated blocks into the Lean examples. Returns the stale files."""
    stale = []
    for path, blocks in lean_files().items():
        text = path.read_text(encoding="utf-8")
        updated = text
        for label, body in blocks.items():
            updated = splice(updated, label, body)
        if updated != text:
            stale.append(path)
            if not check_only:
                path.write_text(updated, encoding="utf-8")
    return stale


# ---------------------------------------------------------------------------- CLI


def _load(path: str) -> dict:
    with open(path, encoding="utf-8") as file:
        return json.load(file)


def _write(value, path: str | None) -> None:
    text = json.dumps(value, indent=1, ensure_ascii=False) + "\n"
    if path:
        Path(path).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    gen = sub.add_parser("generate", help="write a manifest for an input file")
    gen.add_argument("input")
    gen.add_argument("--format", choices=FORMATS, required=True)
    gen.add_argument("--name")
    gen.add_argument("--inline-bytes", action="store_true", help="add each token's hex bytes")
    gen.add_argument("--jsonl", action="store_true",
                     help="write header, tokens and nodes as JSON Lines rows")
    gen.add_argument("-o", "--output")
    chk = sub.add_parser("check", help="check a manifest against an input file")
    chk.add_argument("manifest")
    chk.add_argument("input")
    pages = sub.add_parser("pages", help="page map, straddlers and cut facts")
    pages.add_argument("manifest")
    pages.add_argument("--page-size", type=int, default=512)
    pages.add_argument("--inline", action="store_true", help="annotate tokens instead of a sidecar")
    packing = sub.add_parser("pack", help="leaf packing metrics for Lean literals")
    packing.add_argument("manifest")
    packing.add_argument("input")
    packing.add_argument("--budget", type=int, action="append", required=True)
    packing.add_argument("--max-lean-bytes", type=int, default=1 << 20)
    re_use = sub.add_parser("reuse", help="which nodes of NEW reuse content keys of OLD")
    re_use.add_argument("old")
    re_use.add_argument("new")
    sample = sub.add_parser("sample", help="write deterministic JSON Lines of about SIZE bytes")
    sample.add_argument("output")
    sample.add_argument("--seed", type=int, default=PAGES_SEED)
    sample.add_argument("--size", type=int, default=PAGES_SIZE)
    lean = sub.add_parser("lean", help="regenerate the data blocks of the Lean examples")
    lean.add_argument("--check", action="store_true", help="fail if a block is stale")
    args = parser.parse_args(argv)

    if args.command == "generate":
        data = Path(args.input).read_bytes()
        try:
            manifest = build(data, args.format, args.name or Path(args.input).name,
                             inline_bytes=args.inline_bytes)
        except InputError as error:
            print(f"{args.input}: {error}", file=sys.stderr)
            return 1
        if args.jsonl:
            rows = [{"schema": SCHEMA, "version": VERSION, "input": manifest["input"]}]
            rows += [dict(t, table="tokens") for t in manifest["tokens"]]
            rows += [dict(n, table="nodes") for n in manifest["nodes"]]
            rows += [dict(v, table="views") for v in manifest.get("views", [])]
            text = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)
            if args.output:
                Path(args.output).write_text(text, encoding="utf-8")
            else:
                sys.stdout.write(text)
        else:
            _write(manifest, args.output)
    elif args.command == "check":
        report = check(_load(args.manifest), Path(args.input).read_bytes())
        _write(report, None)
        return 0 if ok(report) else 1
    elif args.command == "pages":
        _write(page_map(_load(args.manifest), args.page_size, inline=args.inline), None)
    elif args.command == "pack":
        rows = pack_metrics(Path(args.input).read_bytes(), _load(args.manifest), args.budget,
                            args.max_lean_bytes)
        _write(rows, None)
        return 0 if all(r["within_limit"] for r in rows) else 1
    elif args.command == "reuse":
        _write(reuse(_load(args.old), _load(args.new)), None)
    elif args.command == "sample":
        Path(args.output).write_bytes(sample_jsonl(args.seed, args.size))
    elif args.command == "lean":
        stale = emit_lean(args.check)
        for path in stale:
            print(f"{'stale' if args.check else 'updated'}: {path.relative_to(ROOT)}")
        return 1 if args.check and stale else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())

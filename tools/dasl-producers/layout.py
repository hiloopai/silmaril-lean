"""Convert the pinned Clang C fixture's textual AST record layouts."""

import re

SCHEMA = "silmaril.dasl-producers.clang-layout/1"
BANNER = "*** Dumping AST Record Layout"
TAG = r"(?:struct|union) [A-Za-z_][A-Za-z_0-9]*"
OFFSET = re.compile(r" *(\d+)(?::(?:(\d+)-(\d+)|(-)))? \|   (\S.*)")
SUMMARY = re.compile(r" +\| \[sizeof=(\d+), align=(\d+)\]")

SIMPLE = re.compile(
    rf"Type: ({TAG})\n\nLayout: <ASTRecordLayout\n"
    r"  Size:(\d+)\n  DataSize:\d+\n  Alignment:(\d+)\n"
    r"  FieldOffsets: \[(\d+(?:, \d+)*)\]>"
)


def blocks(dump):
    """Yield the banner's 1-based line number and the lines following it."""
    start = None
    rows = []
    for number, line in enumerate(dump.splitlines(), 1):
        if line == BANNER:
            if start is not None:
                yield start, rows
            start, rows = number, []
        elif start is not None:
            rows.append(line)
        elif line:
            raise ValueError("unexpected content before Clang layout banner")
    if start is not None:
        yield start, rows


def field_from_row(row, number, decl):
    match = OFFSET.fullmatch(row.rstrip())
    if match is None:
        raise ValueError(f"unsupported Clang field row at line {number}: {row!r}")
    byte, lo, hi, zero, spelling = match.groups()
    bit_offset = 8 * int(byte)
    width = None
    if lo is not None:
        bit_offset += int(lo)
        width = int(hi) - int(lo) + 1
        if int(lo) >= 8 or width <= 0:
            raise ValueError(f"invalid Clang bit range at line {number}")
    elif zero is not None:
        width = 0

    name = decl.get("name")
    qual_type = decl["type"]["qualType"]
    expected_spelling = qual_type if name is None else f"{qual_type} {name}"
    if spelling != expected_spelling or (name is None and width is None):
        raise ValueError(f"unsupported field spelling at line {number}: {spelling!r}")
    expected_width = None
    if decl.get("isBitfield"):
        (expr,) = decl["inner"]
        if expr["kind"] != "ConstantExpr":
            raise ValueError(f"unsupported bitfield width expression at line {number}")
        expected_width = int(expr["value"])
    if width != expected_width:
        raise ValueError(f"bitfield width disagrees with Clang AST at line {number}")
    return {"name": name, "type": qual_type, "bitOffset": bit_offset,
            "bitWidth": width, "line": number}


def detailed_record(start, rows, decls):
    fields = []
    nested = False
    for index, row in enumerate(rows[1:], 1):
        number = start + index + 1
        summary = SUMMARY.fullmatch(row)
        if summary is not None:
            if any(rows[index + 1:]) or len(fields) != len(decls):
                raise ValueError(f"unexpected lines or field count in record at line {start}")
            size, alignment = map(int, summary.groups())
            return size, alignment, number, fields
        if nested and re.fullmatch(r" *\d+(?::(?:\d+-\d+|-))? \| {5,}\S.*", row):
            continue  # The directly nested record has its own layout block.
        if len(fields) == len(decls):
            raise ValueError(f"unexpected field row at line {number}")
        field = field_from_row(row, number, decls[len(fields)])
        fields.append(field)
        nested = re.fullmatch(TAG, field["type"]) is not None
    raise ValueError(f"missing size/alignment summary for record at line {start}")


def convert(dump, simple_dump, ast, provenance, tags):
    decls = {}
    for node in ast["inner"]:
        tag = f"{node.get('tagUsed')} {node.get('name')}"
        if (tag in tags and node["kind"] == "RecordDecl" and node.get("completeDefinition")):
            if tag in decls:
                raise ValueError(f"duplicate Clang AST record {tag!r}")
            fields = node.get("inner", [])
            if any(field["kind"] != "FieldDecl" for field in fields):
                raise ValueError(f"unsupported Clang AST member in {tag!r}")
            decls[tag] = fields
    if set(decls) != set(tags):
        raise ValueError("missing requested record declarations in Clang AST")

    simple = {}
    for _, rows in blocks(simple_dump):
        match = SIMPLE.fullmatch("\n".join(rows).rstrip("\n"))
        if match and match[1] in tags:
            tag, size, alignment, offsets = match.groups()
            if tag in simple:
                raise ValueError(f"duplicate simple layout for {tag!r}")
            simple[tag] = (int(size), int(alignment), list(map(int, offsets.split(", "))))

    records = []
    for start, rows in blocks(dump):
        header = re.fullmatch(rf" *0 \| ({TAG})", rows[0]) if rows else None
        if header is None or header[1] not in tags:
            continue
        tag = header[1]
        if tag not in decls:
            raise ValueError(f"duplicate detailed layout for {tag!r}")
        kind, name = tag.split()
        size, alignment, end, fields = detailed_record(start, rows, decls.pop(tag))
        measured = (8 * size, 8 * alignment, [field["bitOffset"] for field in fields])
        if simple.get(tag) != measured:
            raise ValueError(f"detailed and simple Clang layouts disagree for {tag!r}")
        records.append({"kind": kind, "name": name, "sizeBytes": size,
                        "alignmentBytes": alignment, "lineStart": start, "lineEnd": end,
                        "fields": fields})
    if decls:
        raise ValueError(f"missing Clang layout for {', '.join(decls)}")
    return {"schema": SCHEMA, "provenance": provenance, "records": records}

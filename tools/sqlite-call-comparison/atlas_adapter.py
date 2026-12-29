"""Normalize the pinned #5404 libclang inventory for the comparison."""

from collections import defaultdict
from posixpath import normpath
import re


UNIT = "sqlite3.c"


def coordinate(location):
    if location is not None:
        return tuple(location[key] for key in ("file", "line", "column", "offset"))
    return None


def definitions_by_point(functions):
    return {(coordinate(row["definition"]), row["name"]): row for row in functions}


def source_section_lines(path):
    # Amalgamation markers supply file-level context for review only.
    marker = re.compile(r"/\*+ (Begin file|End of) (\S+) \*+/")
    stack = []
    sections = [None]
    for line in path.read_text().splitlines():
        match = marker.match(line)
        if match and match[1] == "Begin file":
            stack.append(match[2])
        sections.append(stack[-1] if stack else None)
        if match and match[1] == "End of" and stack and stack[-1] == match[2]:
            stack.pop()
    return sections


def adapt(raw, tu_id, source, component):
    sections = source_section_lines(source)
    macros_by_point = defaultdict(set)
    for macro in raw["macros"]:
        macros_by_point[coordinate(macro["site"])].add(macro["name"])

    functions = []
    for row in raw["functions"]:
        location = row["definition"]
        if location["file"] != UNIT:
            raise ValueError(f"unexpected atlas definition file: {location['file']}")
        functions.append({
            "id": f"{tu_id}/{UNIT}:{location['line']}:{location['column']}:{row['name']}",
            "name": row["name"],
            "linkage": row["linkage"],
            "definition": location,
            "definition_spelling": row["spelling"],
            "body": row["body"],
            "section": sections[location["line"]],
            "component": component(row["name"]),
        })
    by_point = definitions_by_point(functions)
    if len(by_point) != len(functions):
        raise ValueError("duplicate atlas definition coordinate and name")

    system = {
        (coordinate(row["location"]), row["name"])
        for row in raw["system_function_definitions"]
    }
    calls = []
    for function, row in zip(functions, raw["functions"], strict=True):
        for index, call in enumerate(row["calls"]):
            callee = call["callee"]
            name = callee["name"] if callee else None
            definition = call["direct_definition"]
            key = (coordinate(definition), name)
            target = by_point.get(key)
            if call["indirect"]:
                kind = "unresolved-indirect"
            elif target:
                kind = "in-unit-direct"
            elif key in system:
                kind = "system-inline-definition"
            elif definition:
                kind = "other-definition"
            elif name and name.startswith(("__builtin_", "__sync_", "__atomic_")):
                kind = "compiler-intrinsic"
            elif callee and callee["location"]:
                kind = "declaration-only"
            else:
                kind = "locationless-direct"
            location = call["site"]
            calls.append({
                "id": [function["id"], str(index)],
                "kind": kind,
                "expression_kind": call["callee_expression"],
                "target": target["id"] if kind == "in-unit-direct" else None,
                "referenced_declaration": callee,
                "referenced_definition": definition,
                "expansion": location,
                # The atlas retains spelling for definitions only.
                "spelling": None,
                "macro_expansions_at_point": sorted(macros_by_point[coordinate(location)]),
            })
    return functions, calls


def checked_includes(raw, manifest):
    # Keep the image's paths rather than resolving them on the analysis host.
    files = {normpath(line.split(maxsplit=1)[1]) for line in manifest.splitlines()}
    seen = {normpath(row["resolved_file"]) for row in raw["includes"] if row["resolved_file"]}
    if missing := seen - files:
        raise ValueError(f"atlas includes absent from Clang compiler dependency list: {sorted(missing)}")
    return sorted(seen)

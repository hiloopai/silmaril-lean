#!/usr/bin/env python3
"""Compare one atlas translation unit with a DASL v1 ELF inventory."""

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
from pathlib import Path

from atlas_adapter import adapt, checked_includes
from elf_adapter import CLONE, check_debug_companion, debug_info, read_inventory
from modular_adapter import adapt as adapt_modular


def read(path):
    return json.loads(path.read_text())


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, data, *, compact=False):
    with path.open("w") as stream:
        json.dump(data, stream, sort_keys=True, indent=None if compact else 2)
        stream.write("\n")


def load_preset(path):
    spec = importlib.util.spec_from_file_location("sqlite_profile", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    def component(label):
        candidates = module.matching_leaves(label)
        return candidates[0] if len(candidates) == 1 else "unclassified"

    parents = set(module.HIERARCHY.values())
    leaves = sorted(set(module.HIERARCHY) - parents)
    return component, leaves


def source_provenance(work, source, archive):
    hashes = {name: sha256(source / name) for name in ("sqlite3.c", "sqlite3.h")}
    build_hashes = {
        name: digest for digest, name in map(str.split, (work / "source.sha256").read_text().splitlines())
    }
    if build_hashes != hashes:
        raise ValueError("comparison source differs from the source staged for the build")
    return {"archive_sha256": archive, **hashes}


def frontend(work, tool):
    hashes = {
        name: digest for digest, name in map(str.split, (work / f"{tool}.includes.sha256").read_text().splitlines())
    }
    search = (work / f"{tool}.include-search.txt").read_text().splitlines()
    begin = search.index("#include \"...\" search starts here:")
    end = search.index("End of search list.")
    macro_file = work / f"{tool}.macros"
    macros = {words[1]: words[2] if len(words) == 3 else ""
              for line in macro_file.read_text().splitlines() if (words := line.split(maxsplit=2))}
    return {
        "version": (work / f"{tool}.version").read_text().splitlines()[0],
        "include_search": search[begin:end],
        "include_sha256": hashes,
        "preprocessed_sha256": sha256(work / f"{tool}.i"),
        "macros_sha256": sha256(macro_file),
        "explicit_defines": {"SQLITE_THREADSAFE": "1"},
        "selected_preprocessor_macros": {name: macros.get(name) for name in (
            "SQLITE_THREADSAFE", "SQLITE_OMIT_LOAD_EXTENSION", "SQLITE_DEFAULT_MMAP_SIZE",
            "SQLITE_MAX_MMAP_SIZE", "SQLITE_OS_UNIX", "NDEBUG", "__GNUC__", "__clang__",
        )},
    }


def preprocess_sample(work):
    signature = "static u32 sqlite3Get4byte(const u8 *p){"
    rows = {}
    for compiler in ("gcc", "clang"):
        _, sep, suffix = (work / f"{compiler}.i").read_text().partition(signature)
        if sep:
            body = suffix.split("}", 1)[0]
            rows[compiler] = [line.strip() for line in body.splitlines()
                              if line.strip() and not line.startswith("#")]
    return rows


def declaration_matches(row, definitions):
    decl = row["declaration"]
    if decl.get("decl_file") != "sqlite3.c":
        return []
    rows = definitions.get((decl.get("name"), decl.get("decl_line")), [])
    columns = [fn for fn in rows if fn["definition"]["column"] == decl.get("decl_column")]
    return sorted(fn["id"] for fn in (columns or rows))


def attribute_nodes(nodes, functions, debug):
    definitions, names, entries = defaultdict(list), defaultdict(list), defaultdict(list)
    for function in functions:
        if location := function["definition"]:
            definitions[function["name"], location["line"]].append(function)
        names[function.get("link_name", function["name"])].append(function["id"])
    for row in debug:
        row["source_candidates"] = declaration_matches(row, definitions)
        if not row["inline"]:
            for start, _ in row["spans"]:
                entries[start].append(row)
    for node in nodes.values():
        if node["kind"] != "function-symbol-span":
            continue
        start = int(node["region"]["start"], 16)
        debug_rows = entries[start]
        dwarf_ids = {key for row in debug_rows for key in row["source_candidates"]}
        exact = {key for name in node["symbol_names"] for key in names[name]}
        clone = {key for name in node["symbol_names"] if CLONE.search(name)
                 for key in names[CLONE.sub("", name)]}
        node.update(dwarf_records=[row["id"] for row in debug_rows],
                    dwarf_candidates=sorted(dwarf_ids), exact_name_candidates=sorted(exact),
                    clone_name_candidates=sorted(clone))
        label_ids = exact | clone
        if len(dwarf_ids) == 1:
            method, selected = "dwarf-entry", dwarf_ids
        elif len(dwarf_ids) > 1:
            method, selected = "ambiguous-dwarf-entry", set()
        elif len(label_ids) == 1:
            method, selected = ("exact-symbol-name" if exact else "clone-suffix"), label_ids
        elif label_ids:
            method, selected = "ambiguous-symbol-name", set()
        else:
            method, selected = "unattributed", set()
        node.update(method=method, source_id=next(iter(selected), None))


def candidate_points(calls, locations):
    """Retain all source candidates on a DWARF line and at a column, when known."""
    lines = {(loc["file"], loc["line"]) for loc in locations}
    points = {(loc["file"], loc["line"], loc["column"]) for loc in locations if loc["column"]}
    at_line, at_point, at_logical_line = [], [], []
    for call in calls:
        if loc := call["expansion"]:
            if (loc["file"], loc["line"]) in lines:
                at_line.append(call["id"])
            if (loc["file"], loc["line"], loc["column"]) in points:
                at_point.append(call["id"])
        if (loc := call.get("logical_location")) and (loc["file"], loc["line"]) in lines:
            at_logical_line.append(call["id"])
    return {"same_line": at_line, "same_point": at_point, "same_logical_line": at_logical_line}


def single_source(rows):
    candidates = {tuple(row["source_candidates"]) for row in rows}
    if len(candidates) == 1:
        ids = next(iter(candidates))
        if len(ids) == 1:
            return ids[0]
    return None


def compare_sites(nodes, sites, debug, lines, inline_at, source_pairs):
    by_id = {row["id"]: row for row in debug}

    for row in debug:
        parent = by_id.get(row["parent"])
        if row["inline"] and parent and row["call_point"]:
            pair = (single_source([parent]), single_source([row]))
            row["source_sites"] = candidate_points(source_pairs.get(pair, ()), [row["call_point"]])

    plt_imports = defaultdict(set)
    for site in sites.values():
        if nodes[site["caller"]]["kind"] == "plt":
            plt_imports[site["caller"]].update(
                hint for hint in site["target_hints"] if nodes[hint]["kind"] == "dynamic-symbol"
            )

    for site in sites.values():
        address = int(site["site"], 16)
        caller = nodes[site["caller"]]
        site["dwarf_locations"] = lines[address]
        site["inline_records"] = sorted(set(inline_at[address]))
        frames = [by_id[key] for key in site["inline_records"]]
        source_caller, caller_method = caller.get("source_id"), caller.get("method")
        if frames:
            depth = max(row["depth"] for row in frames)
            source_caller = single_source([row for row in frames if row["depth"] == depth])
            caller_method = "dwarf-inline" if source_caller else "unattributed-inline"
        site.update(source_caller=source_caller, source_caller_method=caller_method)

        hints = site["target_hints"]
        if site["disposition"] == "plt-entry":
            site["plt_relocation_hints"] = sorted(plt_imports[hints[0]])
        if site["disposition"] != "region-entry" or site["class"] not in {"direct-call", "direct-jump"}:
            continue
        target = nodes[hints[0]]
        if caller["kind"] != "function-symbol-span" or target["kind"] != "function-symbol-span":
            continue

        if site["class"] == "direct-jump":
            partitions = set(caller["dwarf_records"]) & set(target["dwarf_records"])
            if partitions:
                site["shared_dwarf_subprogram_records"] = sorted(partitions)
                continue

        site["direct_function_entry_candidate"] = True
        if not source_caller or not target["source_id"]:
            site["pair_evidence"] = "unattributed"
            continue
        pair = (source_caller, target["source_id"])
        debug_pair = caller_method in {"dwarf-entry", "dwarf-inline"} and target["method"] == "dwarf-entry"
        site.update(source_pair=pair, source_target_method=target["method"],
                    pair_evidence="dwarf" if debug_pair else "label-dependent",
                    source_pair_present=pair in source_pairs)
        if debug_pair:
            site["source_sites"] = candidate_points(source_pairs.get(pair, ()), lines[address])


def counts(items):
    return dict(sorted(Counter(items).items()))


def one_hit(rows, field):
    result = set()
    for row in rows:
        hits = row.get("source_sites", {}).get(field, [])
        if len(hits) == 1:
            result.add(tuple(hits[0]))
    return result


def summary(functions, source_sites, source_pairs, nodes, sites, debug, evidence, leaves):
    functions_by_id = {row["id"]: row for row in functions}
    native = list(sites.values())
    candidate = [row for row in native if row.get("direct_function_entry_candidate")]
    pairs_by_evidence = {
        method: {row["source_pair"] for row in candidate if row["pair_evidence"] == method}
        for method in ("dwarf", "label-dependent")
    }
    inline = [row for row in debug if row["inline"]]
    at_entry = {node["source_id"] for node in nodes.values() if node.get("method") == "dwarf-entry"}
    as_inline = {single_source([row]) for row in inline} - {None}
    symbols = [node for node in nodes.values() if node["kind"] == "function-symbol-span"]
    dwarf_source_point = one_hit(candidate, "same_point")
    dwarf_inline_point = one_hit(inline, "same_point")
    components = {}
    for name in leaves:
        owned = {row["id"] for row in functions if row["component"] == name}
        binary = {node["id"] for node in symbols if node["component"] == name}
        source = [site for site in source_sites if site["id"][0] in owned]
        transfers = [site for site in native if site["caller"] in binary]
        direct = [site for site in transfers if site.get("direct_function_entry_candidate")]
        source_in_unit = [site for site in source if site["kind"] == "in-unit-direct"]
        components[name] = {
            "source_definitions": len(owned),
            "source_sites": len(source),
            "source_in_unit_direct_sites": len(source_in_unit),
            "source_indirect_unresolved_sites": sum(site["kind"] == "unresolved-indirect" for site in source),
            "source_pairs": sum(caller in owned for caller, _ in source_pairs),
            "source_pairs_on_dwarf_binary_pairs": sum(
                caller in owned and (caller, target) in pairs_by_evidence["dwarf"]
                for caller, target in source_pairs
            ),
            "source_coordinate_sites_with_unique_machine_point": sum(
                tuple(site["id"]) in dwarf_source_point for site in source_in_unit
            ),
            "binary_symbol_spans": len(binary),
            "binary_graph_sites": len(transfers),
            "binary_open_sites": sum(site["mode"] == "open" for site in transfers),
            "binary_sites_with_no_target_hints": sum(not site["target_hints"] for site in transfers),
            "binary_direct_function_entry_candidates": len(direct),
            "binary_direct_candidates_on_dwarf_source_pairs": sum(
                site["pair_evidence"] == "dwarf" and site["source_pair_present"] for site in direct
            ),
        }
    source_crossings = counts(
        (functions_by_id[caller]["component"] + " -> " + functions_by_id[target]["component"])
        for caller, target in source_pairs
        if functions_by_id[caller]["component"] != functions_by_id[target]["component"]
    )
    binary_crossings = counts(
        nodes[row["caller"]]["component"] + " -> " + nodes[row["target_hints"][0]]["component"]
        for row in candidate
        if nodes[row["caller"]]["component"] != nodes[row["target_hints"][0]]["component"]
    )

    return {
        "source": {
            "definitions": len(functions),
            "sites": len(source_sites),
            "sites_by_kind": counts(row["kind"] for row in source_sites),
            "sites_with_macro_record_at_expansion_point": sum(bool(row["macro_expansions_at_point"])
                                                               for row in source_sites),
            "sites_with_physical_expansion": sum(row["expansion"] is not None for row in source_sites),
            "sites_with_logical_main_file_line": sum(row.get("logical_location") is not None for row in source_sites),
            "sites_without_physical_expansion_or_logical_main_file_line": sum(
                row["expansion"] is None and row.get("logical_location") is None for row in source_sites
            ),
            "in_unit_direct_pairs": len(source_pairs),
            "in_unit_direct_pairs_on_dwarf_binary_pairs": len(source_pairs.keys() & pairs_by_evidence["dwarf"]),
            "in_unit_direct_pairs_on_label_dependent_binary_pairs": len(
                source_pairs.keys() & pairs_by_evidence["label-dependent"]
            ),
            "in_unit_direct_sites_on_dwarf_binary_pairs": sum(
                len(source_pairs[pair]) for pair in source_pairs.keys() & pairs_by_evidence["dwarf"]
            ),
            "in_unit_direct_sites_with_unique_machine_point": len(dwarf_source_point),
            "in_unit_direct_sites_with_unique_inline_point": len(dwarf_inline_point),
            "in_unit_direct_sites_with_unique_machine_or_inline_point": len(dwarf_source_point | dwarf_inline_point),
            "in_unit_direct_sites_with_unique_machine_logical_line": len(one_hit(candidate, "same_logical_line")),
            "in_unit_direct_sites_with_unique_inline_logical_line": len(one_hit(inline, "same_logical_line")),
            "definitions_with_dwarf_entry": len(at_entry),
            "definitions_with_dwarf_inline_instance": len(as_inline),
            "definitions_with_inline_instance_and_no_dwarf_entry": len(as_inline - at_entry),
        },
        "binary": {
            "graph_nodes": len(nodes),
            "nodes_by_kind": counts(node["kind"] for node in nodes.values()),
            "function_spans_by_source_identity_evidence": counts(node["method"] for node in symbols),
            "spans_with_multiple_elf_symbol_names": sum(len(node["symbol_names"]) > 1 for node in symbols),
            "spans_with_known_gcc_clone_suffix": sum(
                any(CLONE.search(name) for name in node["symbol_names"]) for node in symbols
            ),
            "decoded_transfer_observations": len(evidence["transfers"]),
            "graph_sites": len(native),
            "open_sites": sum(row["mode"] == "open" for row in native),
            "sites_without_target_hints": sum(not row["target_hints"] for row in native),
            "sites_by_class": counts(row["class"] for row in native),
            "sites_by_disposition": counts(row["disposition"] for row in native),
            "indirect_call_sites_without_hints": sum(
                row["class"] == "indirect-call" and not row["target_hints"] for row in native
            ),
            "direct_function_entry_candidates": len(candidate),
            "direct_jumps_between_spans_of_same_dwarf_subprogram": sum(
                "shared_dwarf_subprogram_records" in row for row in native
            ),
            "direct_candidates_by_class": counts(row["class"] for row in candidate),
            "direct_candidates_by_pair_evidence": counts(row["pair_evidence"] for row in candidate),
            "direct_candidates_by_pair_evidence_on_source_pairs": counts(
                row["pair_evidence"] for row in candidate if row.get("source_pair_present")
            ),
            "direct_candidates_with_unique_source_point": sum(
                len(row.get("source_sites", {}).get("same_point", [])) == 1 for row in candidate
            ),
            "direct_candidates_with_unique_source_line": sum(
                len(row.get("source_sites", {}).get("same_line", [])) == 1 for row in candidate
            ),
            "direct_candidates_with_unique_source_logical_line": sum(
                len(row.get("source_sites", {}).get("same_logical_line", [])) == 1 for row in candidate
            ),
            "direct_candidates_with_ambiguous_source_logical_line": sum(
                len(row.get("source_sites", {}).get("same_logical_line", [])) > 1 for row in candidate
            ),
            "distinct_source_candidate_pairs_by_evidence": {
                method: len(pairs) for method, pairs in pairs_by_evidence.items()
            },
            "distinct_overlapping_source_pairs_by_evidence": {
                method: len(pairs & source_pairs.keys()) for method, pairs in pairs_by_evidence.items()
            },
            "dwarf_inline_instances_with_nonempty_ranges": len(inline),
            "dwarf_inline_instances_with_a_source_definition": sum(bool(single_source([row])) for row in inline),
            "file_backed_executable_bytes": byte_count(evidence["file_backed_executable_segments"]),
            "uncovered_executable_bytes": byte_count(evidence["uncovered_executable_ranges"]),
            "uncovered_executable_ranges": len(evidence["uncovered_executable_ranges"]),
            "skipped_symbol_records_or_groups": len(evidence["skipped_symbols"]),
        },
        "components": components,
        "source_cross_component_distinct_pairs": source_crossings,
        "binary_cross_component_direct_entry_sites": binary_crossings,
    }


def byte_count(ranges):
    return sum(int(end, 16) - int(start, 16) for start, end in ranges)


def run(args):
    work, source, elf = args.work, args.source, args.elf
    source_info = source_provenance(work, source, args.archive_sha256)
    clang, gcc = (frontend(work, compiler) for compiler in ("clang", "gcc"))
    clang["argv"] = (work / "clang-frontend-argv.txt").read_text().splitlines()
    gcc["argv"] = [*(work / "common-argv.txt").read_text().splitlines(), "-g0"]
    tu_digest = hashlib.sha256(json.dumps([args.release, source_info, clang], sort_keys=True).encode()).hexdigest()
    component, leaves = load_preset(args.preset)
    source_path = source / "sqlite3.c"
    if args.modular:
        capture_path = work / "c-capture/capture.json"
        capture = read(capture_path)
        graph_path = work / "c-graph/graph.value.json"
        source_graph = read(graph_path)
        source_evidence_path = work / "c-graph/graph.evidence.json"
        source_evidence = read(source_evidence_path)
        if (sha256(work / "c-capture/translation-unit.i") != clang["preprocessed_sha256"]
                or capture["preprocessedSha256"] != clang["preprocessed_sha256"]
                or capture["compiler"]["version"].splitlines()[0] != clang["version"]
                or not source_evidence["model"].endswith("/" + clang["version"])):
            raise ValueError("modular C capture differs from the matched Clang build frontend")
        tu_id = f"sqlite-{args.release}/{source_evidence['captureId']}"
        functions, source_sites = adapt_modular(
            source_graph, source_evidence, capture, source_info["sqlite3.c"],
            source_path.read_bytes().count(b"\n") + 1, tu_id, component,
        )
        source_adapter = {
            "kind": "modular-c",
            "capture_receipt_sha256": sha256(capture_path),
            "source_graph_identity": source_graph[1][0],
            "source_graph_sha256": sha256(graph_path),
            "source_graph_evidence_sha256": sha256(source_evidence_path),
            "definition_location_basis": "preprocessor-line-marker",
            "call_location_basis": "preprocessed-byte-offset-and-logical-line-marker",
            "excluded_caller_sites": source_evidence["excludedCallerSites"],
        }
    else:
        tu_id = f"sqlite-{args.release}/sha256:{tu_digest}"
        atlas_path = work / "atlas-raw.json"
        raw = read(atlas_path)
        if raw["compiler"] != clang["version"]:
            raise ValueError("libclang and Clang driver report different versions")
        clang["atlas_resolved_includes"] = checked_includes(raw, (work / "clang.includes.sha256").read_text())
        functions, source_sites = adapt(raw, tu_id, source_path, component)
        source_adapter = {
            "kind": "atlas",
            "ast_inventory_sha256": sha256(atlas_path),
            "definition_location_basis": "physical-expansion",
            "call_location_basis": "physical-expansion",
        }
    source_pairs = defaultdict(list)
    for call in source_sites:
        if call["target"]:
            source_pairs[call["id"][0], call["target"]].append(call)

    digest = sha256(elf)
    debug_match = None
    if args.compiler == "gcc":
        receipt = read(args.receipt)
        source_archive, = receipt["inputs"]
        expected, = [row["sha256"] for row in receipt["outputs"] if row["object"] == "libsqlite3.so"]
        if (digest != expected or digest != sha256(work / "gcc-rebuilt.so")
                or args.release != receipt["version"] or source_archive["sha256"] != args.archive_sha256):
            raise ValueError("corpus ELF, build receipt, archive and exact GCC rebuild must agree")
        debug_match = check_debug_companion(elf, args.debug)
    elif digest != sha256(args.debug):
        raise ValueError("controlled Clang debug evidence must come from the inventoried ELF")
    graph, evidence = read(args.graph), read(args.evidence)
    nodes, sites = read_inventory(graph, evidence, digest, elf, component)
    source_md5 = hashlib.md5((source / "sqlite3.c").read_bytes(), usedforsecurity=False).hexdigest()
    debug, lines, inline_at, debug_source_md5 = debug_info(
        args.debug, [int(site, 16) for _, site in sites], source_md5,
    )
    if args.compiler == "clang" and debug_source_md5 != [source_md5]:
        raise ValueError("controlled Clang ELF lacks the SQLite line-table checksum")
    attribute_nodes(nodes, functions, debug)
    compare_sites(nodes, sites, debug, lines, inline_at, source_pairs)

    provenance = {
        "release": args.release,
        "source": source_info,
        "source_tu_id": tu_id,
        "source_adapter": source_adapter,
        "compiler_packages": dict(line.split("\t") for line in (work / "packages.tsv").read_text().splitlines()),
        "ast_frontend": clang,
        "elf_frontend": gcc if args.compiler == "gcc" else clang,
        "frontend_match": args.compiler == "clang",
        "preprocessed_sqlite3Get4byte_body": preprocess_sample(work),
        "elf_sha256": digest,
        "exact_corpus_rebuild": debug_match is not None,
        "elf_debug_sha256": sha256(args.debug),
        "dwarf_sqlite3_c_md5": debug_source_md5,
        "debug_companion_check": debug_match,
        "inventory_graph_identity": graph[1][0],
        "inventory_graph_sha256": sha256(args.graph),
        "inventory_evidence_sha256": sha256(args.evidence),
        "component_preset_sha256": sha256(args.preset),
    }
    scope = {key: evidence[key] for key in ("file_backed_executable_segments",
                                            "uncovered_executable_ranges", "skipped_symbols")}
    metrics = summary(functions, source_sites, source_pairs, nodes, sites, debug, evidence, leaves)
    args.output.mkdir()
    write(args.output / "summary.json", {
        "schema": "silmaril/sqlite-call-comparison-summary/v1", "provenance": provenance, **metrics,
    })
    write(args.output / "comparison.json", {
        "schema": "silmaril/sqlite-call-comparison/v1",
        "source_tu_id": tu_id, "inventory_graph_identity": graph[1][0], "scope": scope,
        "source_functions": functions, "source_sites": source_sites,
        "binary_nodes": list(nodes.values()), "binary_sites": list(sites.values()), "dwarf_records": debug,
    }, compact=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", required=True)
    parser.add_argument("--compiler", choices=["gcc", "clang"], required=True)
    parser.add_argument("--archive-sha256", required=True)
    for arg in ("work", "source", "elf", "debug", "graph", "evidence", "preset", "output"):
        parser.add_argument(f"--{arg}", type=Path, required=True)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--modular", action="store_true", help="use the verified modular Clang capture")
    args = parser.parse_args()
    if args.compiler == "gcc" and args.receipt is None:
        parser.error("--receipt is required for a pinned GCC profile")
    if args.compiler == "gcc" and args.modular:
        parser.error("--modular requires the controlled Clang capture and ELF")
    run(args)


if __name__ == "__main__":
    main()

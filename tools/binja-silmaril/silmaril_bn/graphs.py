"""Binary Ninja FlowGraph reports over the loaded artifact."""

from collections import Counter, defaultdict, deque

import binaryninja as bn

from .process import legacy_diagram
from .schema import Span, email_structure

REPORT_LIMIT = 800


class Report:
    def __init__(self, state):
        self.state = state
        # These reports mix structural labels and real addresses. FlowGraphNode.lines
        # serializes address=None as the first token's address (0 for text tokens).
        self.graph = bn.FlowGraph()
        if hasattr(self.graph, "is_addressable"):
            self.graph.is_addressable = False

    def node(self, title, *details, parent=None, span=None):
        node = bn.FlowGraphNode(self.graph)
        if span is not None:
            address = next(
                (p.address for p in self.state.mapping.split(span) if p.address is not None), None,
            )
            details = (span.label(), *details)
            if address is not None and not self.state.mapping.direct:
                details = (f"View address {address:#x}", *details)
        node.lines = [title, *details]
        self.graph.append(node)
        if parent is not None:
            parent.add_outgoing_edge(bn.BranchType.UnconditionalBranch, node)
        return node


def layout_graph(state):
    artifact = state.artifact
    report = Report(state)
    root = report.node(artifact.path, artifact.schema, f"{artifact.size:,} bytes", span=Span(0, artifact.size))
    if artifact.segments:
        segments = report.node(f"Segments ({len(artifact.segments)})", parent=root)
        for segment in artifact.segments:
            report.node(f"{segment.name} #{segment.index}", f"VA {segment.vaddr:#x}, memsz {segment.memsz:#x}",
                        parent=segments, span=segment.span)
    sections = tuple(email_structure(artifact)) if artifact.format == "email" else artifact.sections
    if sections:
        group = report.node(f"Logical sections ({len(sections)})", parent=root)
        for section in sections[:REPORT_LIMIT]:
            detail = section.kind if artifact.format == "email" else f"VA {section.addr:#x}"
            report.node(section.name or "Unnamed section", detail, parent=group, span=section.span)
        if len(sections) > REPORT_LIMIT:
            report.node(f"{len(sections) - REPORT_LIMIT:,} more sections", parent=group)
    regions = report.node(f"File regions ({len(artifact.regions)})", parent=root)
    for row in artifact.regions[:REPORT_LIMIT]:
        report.node(row.name or row.kind, row.kind, parent=regions, span=row.span)
    if len(artifact.regions) > REPORT_LIMIT:
        report.node(f"{len(artifact.regions) - REPORT_LIMIT:,} more regions", parent=regions)
    coverage = report.node("Coverage", parent=root)
    byte_counts = Counter()
    run_counts = Counter()
    for row in artifact.coverage:
        byte_counts[row.kind] += row.span.length
        run_counts[row.kind] += 1
    for kind in sorted(byte_counts):
        report.node(kind, f"{byte_counts[kind]:,} bytes in {run_counts[kind]:,} interval(s)", parent=coverage)
    unmapped = state.mapping.unmapped
    if unmapped:
        report.node(
            f"Raw-only in this view ({len(unmapped)} intervals)",
            f"{sum(s.length for s in unmapped):,} bytes",
            *(s.label() for s in unmapped[:8]), parent=coverage,
        )
    if artifact.unparsed_symbol_tables:
        report.node("Unread symbol tables", str(artifact.unparsed_symbol_tables), parent=root)
    return report.graph


def cst_graph(state):
    artifact = state.artifact
    nodes = artifact.cst_nodes
    children = defaultdict(list)
    for row in sorted(nodes, key=lambda n: n.order):
        children[row.parent].append(row)
    report = Report(state)
    if not nodes:
        report.node(artifact.format.upper(), f"{artifact.size:,} bytes")
        return report.graph
    by_span = {}
    for row in reversed(nodes):
        if row.kind != "group":
            by_span[row.span] = row.id
    edges_by_node = defaultdict(list)
    root_row = children[None][0]
    for edge in artifact.morphisms:
        edges_by_node[by_span.get(edge.span, root_row.id)].append(edge)
    queue = deque([(root_row, None)])
    seen = set()
    root = None
    while queue and len(seen) < REPORT_LIMIT:
        row, parent = queue.popleft()
        if row.id in seen:
            continue
        seen.add(row.id)
        details = [f"{row.kind} · {row.provenance}".rstrip(" ·")]
        title = row.name or row.kind
        if root is None:
            title = f"{artifact.format.upper()} · {title}"
            details.insert(0, f"{artifact.size:,} bytes" + (" · byte-exact" if artifact.byte_exact else ""))
        morphisms = edges_by_node.get(row.id, ())
        details.extend(edge.description for edge in morphisms[:5])
        if len(morphisms) > 5:
            details.append(f"{len(morphisms) - 5:,} more morphisms at this span")
        node = report.node(title, *details, parent=parent, span=row.span)
        if root is None:
            root = node
        queue.extend((child, node) for child in children[row.id])
    if len(seen) < len(nodes):
        report.node(f"{len(nodes) - len(seen):,} additional CST nodes outside this report", parent=root)
    return report.graph


def _retention(grade):
    if isinstance(grade, dict):
        retained = [k.removeprefix("retains_").replace("_", " ") for k, kept in grade.items() if kept]
        return f"retains {', '.join(retained) or 'none'}"
    return str(grade) if grade else ""


def _ports(ids, wires):
    names = [wires[w].object for w in ids]
    if len(names) > 6:
        names = [*names[:5], f"… ({len(ids)} wires)"]
    return " ⊗ ".join(names)


def _visible_boxes(diagram, producers, wires, limit):
    if len(diagram.boxes) <= limit:
        return {b.id for b in diagram.boxes}
    by_id = {b.id: b for b in diagram.boxes}
    important = {"Header", "SymbolTable", "SymbolTableSlice", "StringTableSlice"}
    ranked = sorted(diagram.boxes, key=lambda b: (
        -int(len(b.inputs) > 1),
        -int(any(wires[w].object in important for w in b.outputs)),
    ))
    visible = set()
    for box in ranked:
        needed, queue = set(), [box.id]
        while queue:
            key = queue.pop()
            if key in visible or key in needed:
                continue
            needed.add(key)
            queue.extend(producers[w] for w in by_id[key].inputs if w in producers)
        if len(visible) + len(needed) <= limit:
            visible.update(needed)
        if len(visible) == limit:
            break
    return visible


def _draw_process(report, diagram):
    wires = {w.id: w for w in diagram.wires}
    producers = {w: b.id for b in diagram.boxes for w in b.outputs}
    visible = _visible_boxes(diagram, producers, wires, max(1, REPORT_LIMIT // 2))
    styles = {
        "decoded": bn.BranchType.TrueBranch,
        "grade_lowered": bn.BranchType.TrueBranch,
        "dropped": bn.BranchType.FalseBranch,
    }

    def connect(source, target, wire_id):
        source.add_outgoing_edge(styles.get(wires[wire_id].kind, bn.BranchType.UnconditionalBranch), target)

    sources = {}
    for wire_id in diagram.inputs:
        wire = wires[wire_id]
        sources[wire_id] = report.node(f"IN │ {wire.object}", diagram.category, diagram.monoidal, span=wire.span)
    nodes = {}
    for box in diagram.boxes:
        if box.id not in visible:
            continue
        title = {"copy": "Δ  ", "split": "⊗  ", "discard": "⏚  ", "morphism": ""}[box.op] + box.label
        if box.op == "morphism":
            title += f"  [{box.kind}]"
        details = [f"in: {_ports(box.inputs, wires)}"]
        if box.op == "split":
            details.append(box.kind)
        if box.outputs:
            details.append(f"out: {_ports(box.outputs, wires)}")
        if retention := _retention(box.retention):
            details.append(retention)
        nodes[box.id] = report.node(title, *details, span=box.span)
        sources.update((w, nodes[box.id]) for w in box.outputs)
    for box in diagram.boxes:
        if box.id in nodes:
            for wire_id in box.inputs:
                connect(sources[wire_id], nodes[box.id], wire_id)
    omitted = [b for b in diagram.boxes if b.id not in visible]
    outputs = [w for w in diagram.outputs if w in sources]
    budget = max(0, REPORT_LIMIT - len(nodes) - len(diagram.inputs))
    if omitted or len(outputs) > budget:
        budget = max(0, budget - 1)
    for wire_id in outputs[:budget]:
        wire = wires[wire_id]
        details = tuple(filter(None, (_retention(wire.retention),)))
        node = report.node(f"OUT │ {wire.object}", *details, span=wire.span)
        connect(sources[wire_id], node, wire_id)

    if omitted or len(outputs) > budget:
        section_lanes = sum(
            wires[w].object == "SectionPayload" for b in omitted for w in b.outputs
        )
        title = f"{section_lanes:,} more section lanes" if section_lanes else "More process steps"
        summary = report.node(title, f"{len(omitted):,} boxes and {max(0, len(outputs) - budget):,} visible-lane endpoints omitted")
        anchor = next((w for b in omitted for w in b.inputs if w in sources), None)
        if anchor is None and len(outputs) > budget:
            anchor = outputs[budget]
        if anchor is not None:
            connect(sources[anchor], summary, anchor)


def provenance_graph(state):
    report = Report(state)
    artifact = state.artifact
    diagram = artifact.process_diagram or legacy_diagram(artifact)
    if diagram is not None:
        _draw_process(report, diagram)
    theorems = artifact.theorems
    if not theorems:
        return report.graph
    root = report.node("Lean theorem provenance", f"{len(theorems):,} declarations")
    groups = defaultdict(list)
    for theorem in theorems:
        groups[theorem.group].append(theorem)
    for group, rows in sorted(groups.items()):
        node = report.node(group, f"{len(rows):,} declarations", parent=root)
        limit = max(1, REPORT_LIMIT // len(groups))
        for theorem in rows[:limit]:
            windows = [w.label() for w in theorem.windows[1:]] if theorem.windows else ["Whole-file context"]
            axioms = f"Axioms: {', '.join(theorem.axioms) or 'none'}"
            report.node(
                theorem.decl, theorem.part or theorem.kind, *windows, axioms,
                f"{theorem.status} · kernelOnly: {theorem.kernel_only}", parent=node,
                span=theorem.windows[0] if theorem.windows else None,
            )
        if len(rows) > limit:
            report.node(f"{len(rows) - limit:,} more declarations", parent=node)
    return report.graph

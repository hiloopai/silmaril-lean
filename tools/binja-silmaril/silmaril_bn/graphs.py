"""Binary Ninja FlowGraph reports over the loaded artifact."""

from collections import Counter, defaultdict, deque

import binaryninja as bn

from .schema import Span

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
            if address is not None and not self.state.mapping.raw:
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
    segments = report.node(f"Segments ({len(artifact.segments)})", parent=root)
    for segment in artifact.segments:
        report.node(f"{segment.name} #{segment.index}", f"VA {segment.vaddr:#x}, memsz {segment.memsz:#x}",
                    parent=segments, span=segment.span)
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
    nodes = state.artifact.cst_nodes
    children = defaultdict(list)
    for row in sorted(nodes, key=lambda n: n.order):
        children[row.parent].append(row)
    report = Report(state)
    queue = deque([(children[None][0], None)])
    seen = set()
    root = None
    while queue and len(seen) < REPORT_LIMIT:
        row, parent = queue.popleft()
        if row.id in seen:
            continue
        seen.add(row.id)
        node = report.node(
            row.name or row.kind, f"{row.kind} · {row.provenance}", parent=parent, span=row.span,
        )
        if root is None:
            root = node
        queue.extend((child, node) for child in children[row.id])
    if len(seen) < len(nodes):
        report.node(f"{len(nodes) - len(seen):,} additional CST nodes outside this report", parent=root)
    return report.graph


def provenance_graph(state):
    report = Report(state)
    theorems = state.artifact.theorems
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

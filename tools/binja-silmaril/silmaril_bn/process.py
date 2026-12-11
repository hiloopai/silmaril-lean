"""Recover parser process topology from sidecars predating explicit wire IDs."""

from collections import defaultdict, deque

from .schema import ProcessBox, ProcessDiagram, Span, Wire


def _encloses(outer, inner):
    return outer.offset <= inner.offset and inner.end <= outer.end


def legacy_diagram(artifact):
    """Recover chains by matching decoder endpoints in the smallest enclosing span."""
    edges = artifact.morphisms
    if not edges:
        return None
    by_target = defaultdict(list)
    for index, edge in enumerate(edges):
        by_target[edge.target].append(index)
    children = defaultdict(list)
    roots = defaultdict(list)
    for index, edge in enumerate(edges):
        candidates = (
            i for i in by_target[edge.source]
            if _encloses(edges[i].span, edge.span)
            and (edges[i].span.length > edge.span.length or i < index)
        )
        parent = min(candidates, key=lambda i: (edges[i].span.length, -i), default=None)
        if parent is None:
            roots[edge.source].append(index)
        else:
            children[parent].append(index)

    wires, boxes, inputs = [], [], []

    def wire(obj, span, kind="bytes", retention=None):
        w = Wire(f"w{len(wires)}", obj, span, kind, retention)
        wires.append(w)
        return w

    def box(op, kind, label, source, targets, span, retention=None):
        boxes.append(ProcessBox(f"b{len(boxes)}", op, kind, label, (source.id,),
                                tuple(w.id for w in targets), span, retention))

    def branch(source, indices):
        if len(indices) == 1:
            return [(source, indices[0])]
        ordered = sorted(indices, key=lambda i: (edges[i].span.offset, edges[i].span.length))
        spans = [edges[i].span for i in ordered]
        disjoint = all(a.end <= b.offset for a, b in zip(spans, spans[1:]))
        if disjoint:
            cursor = source.span.offset
            ports, lanes = [], []
            for i, span in zip(ordered, spans):
                if cursor < span.offset:
                    ports.append(wire("Remaining bytes", Span(cursor, span.offset - cursor), "framing"))
                part = wire(source.object, span, source.kind, source.retention)
                ports.append(part)
                lanes.append((part, i))
                cursor = span.end
            if cursor < source.span.end:
                ports.append(wire("Remaining bytes", Span(cursor, source.span.end - cursor), "framing"))
            box("split", "File spans", "Split disjoint spans", source, ports, source.span)
            return lanes
        ports = [wire(source.object, source.span, source.kind, source.retention) for _ in indices]
        box("copy", "Parser", "Share source bytes", source, ports, source.span)
        return list(zip(ports, indices))

    queue = deque()
    for obj, indices in roots.items():
        port = wire(obj, Span(0, artifact.size))
        inputs.append(port.id)
        queue.extend(branch(port, indices))
    while queue:
        source, index = queue.popleft()
        edge = edges[index]
        drops_raw = isinstance(edge.retention, dict) and edge.retention.get("retains_raw_link") is False
        target = wire(edge.target, edge.span, "decoded" if drops_raw else "bytes", edge.retention)
        ports = [target]
        if drops_raw:
            dropped = wire("RawLink", edge.span, "dropped")
            ports.append(dropped)
        box("morphism", edge.kind, edge.label or edge.target, source, ports, edge.span, edge.retention)
        if drops_raw:
            box("discard", edge.kind, "Drop raw link", dropped, (), edge.span, edge.retention)
        if children[index]:
            queue.extend(branch(target, children[index]))

    consumed = {wire_id for b in boxes for wire_id in b.inputs}
    category = "Graded Retention DecoderParser" if any(e.retention is not None for e in edges) else edges[0].kind
    return ProcessDiagram(category, "SymmetricMonoidal + CopyDelete", tuple(inputs),
                          tuple(w.id for w in wires if w.id not in consumed), tuple(wires), tuple(boxes))

"""Apply and remove annotations owned by Silmaril."""

from __future__ import annotations

from bisect import bisect_right
from collections import OrderedDict, defaultdict
from dataclasses import dataclass
import json

from .mapping import FileMapping, related_views
from .runner import validate_input
from .schema import Coverage, Span, normalize

ARTIFACT = "silmaril.artifact"
ANNOTATIONS = "silmaril.annotations"
TAG_ICONS = {
    "Decoded": "🔵", "Zero Pad": "⚪", "Nonzero Gap": "🔴",
    "Theorem": "🟣", "Region": "🟢", "Symbol Diff": "🟠",
    "Token": "🔹", "CST": "🌿", "Morphism": "➡️",
}
COVERAGE_TAGS = {
    "layout_decoded": "Decoded", "decoded": "Decoded", "zero_pad": "Zero Pad", "nonzero_gap": "Nonzero Gap",
}

_cache = OrderedDict()


def _metadata(bv, key):
    try:
        value = bv.query_metadata(key)
    except KeyError:
        return None
    return json.loads(value) if value else None


class ViewArtifact:
    def __init__(self, bv, artifact, raw_source=None):
        self.artifact = artifact
        self.raw_source = raw_source
        self.mapping = FileMapping(bv, artifact)
        self.coverage = artifact.coverage
        self.coverage_starts = tuple(row.span.offset for row in self.coverage)
        self.token_starts = tuple(row.span.offset for row in artifact.tokens)
        self.regions = sorted(artifact.regions, key=lambda r: r.span.offset)
        self.region_starts = tuple(r.span.offset for r in self.regions)
        max_end = 0
        self.region_ends = []
        for row in self.regions:
            max_end = max(max_end, row.span.end)
            self.region_ends.append(max_end)
        self.proofs = defaultdict(list)
        default_anchor = next((p.address for p in self.mapping.chunks if p.address is not None), None)
        for theorem in artifact.theorems:
            anchors = {
                piece.address
                for window in theorem.windows
                for piece in self.mapping.split(window)
                if piece.address is not None
            }
            for window in theorem.windows:
                if not window.length:
                    addr = self.mapping.offset_to_address(window.offset)
                    if addr is not None:
                        anchors.add(addr)
            if not theorem.windows and default_anchor is not None:
                anchors.add(default_anchor)
            for addr in anchors:
                self.proofs[addr].append(theorem)
        self.proof_badges = {}
        for addr, thms in self.proofs.items():
            axioms = sorted({axiom for theorem in thms for axiom in theorem.axioms})
            summary = ", ".join(axioms[:3]) or "none"
            if len(axioms) > 3:
                summary += f" +{len(axioms) - 3}"
            kernel = "" if all(t.kernel_only for t in thms) else ", review axioms/status"
            self.proof_badges[addr] = f"{len(thms)} theorem(s), axioms {summary}{kernel}"

    def badge(self, addr):
        parts = []
        off = self.mapping.address_to_offset(addr)
        if off is not None:
            i = bisect_right(self.coverage_starts, off) - 1
            if i >= 0 and off < self.coverage[i].span.end:
                kind = self.coverage[i].kind
                parts.append(COVERAGE_TAGS.get(kind, kind.replace("_", " ")))
            i = bisect_right(self.token_starts, off) - 1
            if i >= 0 and off < self.artifact.tokens[i].span.end:
                token = self.artifact.tokens[i]
                parts.append(token.name or token.kind)
            i = bisect_right(self.region_starts, off) - 1
            region = None
            while i >= 0 and self.region_ends[i] > off:
                row = self.regions[i]
                if off < row.span.end and (region is None or row.span.length < region.span.length):
                    region = row
                i -= 1
            if region is not None:
                name = region.name or region.kind
                if name not in parts:
                    parts.append(name)
        if addr in self.proof_badges:
            parts.append(self.proof_badges[addr])
        return " · ".join(parts)


def _remember(bv, state):
    _cache[bv] = state
    _cache.move_to_end(bv)
    if len(_cache) > 8:
        _cache.popitem(last=False)
    return state


def loaded_artifact(bv):
    if bv in _cache:
        _cache.move_to_end(bv)
        return _cache[bv]
    data = _metadata(bv, ARTIFACT)
    source = None
    if data is None:
        raw = bv.file.raw
        if raw is not None and raw != bv:
            data = _metadata(raw, ARTIFACT)
            source = raw
    if data is None:
        return None
    return _remember(bv, ViewArtifact(bv, normalize(data), source))


def reset_artifact_cache():
    _cache.clear()


def clear_annotations(bv):
    """Remove recorded tag IDs and exact proof comment blocks."""
    state = _metadata(bv, ANNOTATIONS)
    if state:
        owned_tags = set(state["tags"])
        if owned_tags:
            for addr, tag in bv.get_tags(auto=False):
                if tag.id in owned_tags:
                    bv.remove_user_data_tag(addr, tag)
        for addr, block in state["comments"]:
            comment = bv.get_comment_at(addr) or ""
            for owned in ("\n\n" + block, block + "\n\n", block):
                if owned in comment:
                    bv.set_comment_at(addr, comment.replace(owned, "", 1))
                    break
        if hasattr(bv, "tags_by_type"):
            for name, type_id in state["types"]:
                tag_type = bv.get_tag_type(name)
                if tag_type is not None and tag_type.id == type_id and not bv.tags_by_type(tag_type):
                    bv.remove_tag_type(name)
        bv.remove_metadata(ANNOTATIONS)
    bv.remove_metadata(ARTIFACT)
    _cache.pop(bv, None)
    for view, cached in tuple(_cache.items()):
        if cached.raw_source is not None and cached.raw_source == bv:
            _cache.pop(view)


@dataclass(frozen=True)
class SymbolDiff:
    offset: int | None
    address: int | None
    text: str


def symbol_diffs(bv, mapping):
    """Compare defined, addressable symbols by raw name and mapped address."""
    if not mapping.artifact.symbols:
        return
    # SymbolMapping already keys by raw name, decoding non-UTF-8 names with charmap.
    names = {name: {symbol.address for symbol in symbols} for name, symbols in bv.symbols.items()}
    seen = set()
    for symbol in mapping.artifact.symbols:
        if (not symbol.name or symbol.shndx == 0 or
                (symbol.shndx is not None and symbol.shndx >= 0xff00) or
                symbol.type_name in ("SECTION", "FILE", "TLS") or
                (symbol.info is not None and (symbol.info & 0xf) in (3, 4, 6))):
            continue
        off = mapping.symbol_file_offset(symbol)
        addr = mapping.offset_to_address(off) if off is not None else None
        relocatable = mapping.artifact.header.get("type") in (1, "ET_REL", "REL")
        candidate = symbol.value + mapping.rebase
        if (addr is None and not relocatable and 0 <= candidate < 2**64 and
                any(seg.vaddr <= symbol.value < seg.vaddr + seg.memsz for seg in mapping.loads) and
                bv.is_valid_offset(candidate)):
            addr = candidate
        if addr is None or (symbol.name, addr) in seen:
            continue
        seen.add((symbol.name, addr))
        candidates = names.get(symbol.name)
        if not candidates:
            yield SymbolDiff(off, addr, f"Silmaril-only: {symbol.name} at {addr:#x} ({symbol.table})")
        elif addr not in candidates:
            other = ", ".join(f"{v:#x}" for v in sorted(candidates))
            yield SymbolDiff(off, addr, f"Address mismatch: {symbol.name}, Silmaril {addr:#x}, BN {other}")


def _coverage_runs(rows):
    """Merge neighboring equal classes for tags, including fine-grained CST token streams."""
    last = None
    for row in rows:
        if last is not None and last.kind == row.kind and last.span.end == row.span.offset:
            last = Coverage(Span(last.span.offset, last.span.length + row.span.length), row.kind)
        else:
            if last is not None:
                yield last
            last = row
    if last is not None:
        yield last


def _proof_text(theorem):
    origin = f"{theorem.file}:{theorem.line}" if theorem.line is not None else theorem.file
    windows = ", ".join(w.label() for w in theorem.windows) or "whole-file context"
    return "\n".join((
        f"{theorem.group} · {theorem.decl}",
        f"Part: {theorem.part or '—'} · {windows}",
        f"Axioms: {', '.join(theorem.axioms) or 'none'} · kernelOnly: {theorem.kernel_only}"
        f" · status: {theorem.status}",
        origin,
        theorem.statement or "",
    )).strip()


def _apply(bv, data, state, diffs):
    tags = defaultdict(set)
    comments = []
    created_types = []
    for row in _coverage_runs(state.coverage):
        for piece in state.mapping.split(row.span):
            if piece.address is not None:
                kind = COVERAGE_TAGS.get(row.kind, "Region")
                tags[piece.address].add((kind, f"{row.kind}: {piece.span.label()}"))
    regions = state.artifact.overlays if state.mapping.direct and state.artifact.overlays else state.regions
    for row in regions:
        for piece in state.mapping.split(row.span):
            if piece.address is not None:
                tags[piece.address].add(("Region", f"{row.kind} · {row.name or row.kind}: {piece.span.label()}"))
    if state.mapping.direct:
        for kind, entries in (("Token", state.artifact.tokens), ("CST", state.artifact.cst_nodes)):
            for row in entries:
                if row.span.length:
                    addr = state.mapping.offset_to_address(row.span.offset)
                    if addr is not None:
                        tags[addr].add((kind, f"{row.name or row.kind} · {row.kind}: {row.span.label()}"))
        for edge in state.artifact.morphisms:
            addr = state.mapping.offset_to_address(edge.span.offset)
            if addr is not None:
                tags[addr].add(("Morphism", f"{edge.description} · {edge.kind}: {edge.span.label()}"))
    for addr, theorems in state.proofs.items():
        tags[addr].add(("Theorem", state.proof_badges[addr]))
        block = "[Silmaril proofs]\n" + "\n\n".join(map(_proof_text, theorems)) + "\n[/Silmaril proofs]"
        comments.append((addr, block))
    for diff in diffs:
        addr = diff.address
        if state.mapping.raw:
            addr = state.mapping.offset_to_address(diff.offset) if diff.offset is not None else None
        if addr is not None:
            tags[addr].add(("Symbol Diff", diff.text))

    tag_ids_before = {tag.id for _, tag in bv.get_tags(auto=False)} if tags else set()
    applied_comments = []
    try:
        kinds = {kind for entries in tags.values() for kind, _ in entries}
        for kind in sorted(kinds):
            name = f"Silmaril {kind}"
            if bv.get_tag_type(name) is None:
                created_types.append((name, bv.create_tag_type(name, TAG_ICONS[kind]).id))
        for addr, entries in tags.items():
            for kind, text in sorted(entries):
                bv.add_tag(addr, f"Silmaril {kind}", text, user=True)
        for addr, block in comments:
            old = bv.get_comment_at(addr)
            bv.set_comment_at(addr, old + "\n\n" + block if old else block)
            applied_comments.append((addr, block))
    finally:
        added = [
            tag.id for addr, tag in (bv.get_tags(auto=False) if tags else ())
            if tag.id not in tag_ids_before and tag.type.name.startswith("Silmaril ")
            and (tag.type.name.removeprefix("Silmaril "), tag.data) in tags.get(addr, ())
        ]
        bv.store_metadata(ANNOTATIONS, json.dumps({
            "tags": added, "comments": applied_comments, "types": created_types,
        }, ensure_ascii=False))
    bv.store_metadata(ARTIFACT, json.dumps(data, separators=(",", ":"), ensure_ascii=False))
    _remember(bv, state)


def annotation_views(bv, format_name):
    """Annotate the active view, Raw, and the matching structured view when present."""
    matching = {"elf": "ELF", "email": "EML"}.get(format_name)
    return tuple(view for view in related_views(bv) if view == bv or view.view_type in ("Raw", matching))


def annotate_views(bv, data):
    """Validate against Raw bytes and apply the same document to both views."""
    artifact = normalize(data)
    raw = bv.file.raw
    if raw is None:
        raise ValueError("The active BinaryView has no Raw backing")
    validate_input(raw, artifact)
    views = annotation_views(bv, artifact.format)
    states = [(view, ViewArtifact(view, artifact)) for view in views]
    diffs = {view: tuple(symbol_diffs(view, state.mapping)) for view, state in states if not state.mapping.raw}
    raw_diffs = next(iter(diffs.values()), ())
    for view, state in states:
        clear_annotations(view)
        _apply(view, data, state, raw_diffs if state.mapping.raw else diffs[view])
    return artifact

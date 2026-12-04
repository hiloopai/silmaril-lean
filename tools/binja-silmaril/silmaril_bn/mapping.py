"""Map file spans to a view, retaining the pieces with no virtual address."""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass

from .schema import SilmarilArtifact, Span


@dataclass(frozen=True)
class MappedSpan:
    span: Span
    address: int | None


class FileMapping:
    def __init__(self, bv, artifact: SilmarilArtifact):
        self.view = bv
        self.artifact = artifact
        self.raw = bv.view_type == "Raw"
        self.direct = self.raw or bv.view_type == "EML"
        self.loads = tuple(seg for seg in artifact.segments if seg.kind == 1)
        self.rebase = 0 if self.direct else self._image_slide()
        self.sections = {s.index: s for s in artifact.sections}
        if self.direct:
            self.chunks = (MappedSpan(Span(0, artifact.size), bv.start if self.raw else 0),)
        else:
            # BN can map relocatable ELF sections and custom segments absent from PT_LOAD.
            cuts = {0, artifact.size}
            for seg in self.loads:
                if seg.span.length:
                    cuts.update((seg.span.offset, seg.span.end))
            for seg in bv.segments:
                if seg.data_length:
                    cuts.update((
                        min(artifact.size, seg.data_offset),
                        min(artifact.size, seg.data_offset + seg.data_length),
                    ))
            bounds = sorted(cuts)
            self.chunks = tuple(
                MappedSpan(Span(start, end - start), self._lookup(start))
                for start, end in zip(bounds, bounds[1:])
            )
        self.starts = tuple(c.span.offset for c in self.chunks)

    def _image_slide(self):
        bv = self.view
        if hasattr(bv, "original_image_base") and hasattr(bv, "image_base"):
            return bv.image_base - bv.original_image_base
        # Binary Ninja 4.1 exposes file mappings but lacks the image-base properties.
        slides = set()
        for seg in self.loads:
            if seg.span.length:
                addr = bv.get_address_for_data_offset(seg.span.offset)
                if addr is not None:
                    slides.add(addr - seg.vaddr)
        return next(iter(slides)) if len(slides) == 1 else 0

    def _lookup(self, off):
        addr = self.view.get_address_for_data_offset(off)
        if addr is not None:
            return addr
        for seg in self.loads:
            if seg.span.offset <= off < seg.span.end:
                addr = seg.vaddr + self.rebase + off - seg.span.offset
                if not 0 <= addr < 2**64:
                    continue
                # A declared load address can land in a BN BSS or overlay segment.
                # Use it only when the active view confirms its backing, or exposes
                # the address without a segment record.
                backing = self.view.get_segment_at(addr)
                if backing is not None:
                    if self.view.get_data_offset_for_address(addr) == off:
                        return addr
                elif self.view.is_valid_offset(addr):
                    return addr
        return None

    def split(self, span: Span):
        """Yield the mapped and file-only pieces of a positive-length file span."""
        if not span.length:
            return
        i = max(0, bisect_right(self.starts, span.offset) - 1)
        while i < len(self.chunks):
            chunk = self.chunks[i]
            if chunk.span.offset >= span.end:
                break
            lo = max(chunk.span.offset, span.offset)
            hi = min(chunk.span.end, span.end)
            if lo < hi:
                addr = None if chunk.address is None else chunk.address + lo - chunk.span.offset
                yield MappedSpan(Span(lo, hi - lo), addr)
            i += 1

    def offset_to_address(self, offset):
        return next((p.address for p in self.split(Span(offset, 1))), None)

    def address_to_offset(self, address):
        if self.direct:
            offset = address - self.chunks[0].address
            return offset if 0 <= offset < self.artifact.size else None
        off = self.view.get_data_offset_for_address(address)
        if off is not None and 0 <= off < self.artifact.size:
            return off
        for chunk in self.chunks:
            if chunk.address is not None and chunk.address <= address < chunk.address + chunk.span.length:
                return chunk.span.offset + address - chunk.address
        return None

    @property
    def unmapped(self):
        return tuple(c.span for c in self.chunks if c.address is None)

    def symbol_file_offset(self, symbol):
        section = self.sections.get(symbol.shndx)
        if self.artifact.header.get("type") in (1, "ET_REL", "REL") and section:
            if symbol.value < section.span.length:
                return section.span.offset + symbol.value
            return None
        # Prefer the section for ordinary symbols, including overlapping loads.
        if section and section.addr <= symbol.value < section.addr + section.span.length:
            return section.span.offset + symbol.value - section.addr
        for seg in self.loads:
            if seg.vaddr <= symbol.value < seg.vaddr + seg.span.length:
                return seg.span.offset + symbol.value - seg.vaddr
        return None


def related_views(bv):
    """Use the active view, Raw, and any already open format views."""
    views = [bv]
    raw = bv.file.raw
    if raw is not None and raw != bv:
        views.append(raw)
    for name in ("ELF", "EML"):
        if bv.view_type != name and name in bv.file.existing_views:
            view = bv.file.get_view_of_type(name)
            if view is not None:
                views.append(view)
    return tuple(views)

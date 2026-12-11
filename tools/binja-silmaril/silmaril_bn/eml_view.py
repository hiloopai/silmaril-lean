"""Linear Binary Ninja view of the original email wire bytes."""

from contextvars import ContextVar
from dataclasses import replace
from pathlib import Path
import re

import binaryninja as bn

from .annotator import annotate_views, loaded_artifact
from .runner import SETTING, run_view, validate_input
from .schema import PARSE_TREE, email_structure, load_document, normalize

_PROBE_LIMIT = 64 * 1024
_BINARY_MAGIC = (
    b"\x7fELF", b"MZ", b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
    b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca", b"%PDF", b"PK\x03\x04", b"PK\x05\x06",
    b"PK\x07\x08", b"\x89PNG\r\n\x1a\n", b"GIF87a", b"GIF89a", b"\x1f\x8b",
    b"SQLite format 3\x00",
)
_FIELD = re.compile(rb"[!-9;-~]+[ \t]*:")
_SEPARATOR = re.compile(rb"\r?\n\r?\n")
_SYMBOL_PART = re.compile(r"[^a-z0-9_]+")
_TEXT_TOKENS = {
    "field_name", "pre_colon_whitespace", "colon", "field_value", "crlf",
    "header_body_separator", "boundary", "preamble", "epilogue",
}
_initial_document = ContextVar("silmaril_initial_email_document", default=None)


def _filename(view):
    return getattr(view.file, "original_filename", None) or ""


def _sidecar(view):
    if filename := _filename(view):
        path = Path(filename)
        for candidate in (Path(f"{path}.silmaril.json"), path.with_suffix(".silmaril.json")):
            if candidate.is_file():
                return load_document(candidate)
    return None


def _unique(name, used):
    base = _SYMBOL_PART.sub("_", name.lower()).strip("_") or "unnamed"
    name, number = base, 1
    while name in used:
        number += 1
        name = f"{base}_{number}"
    used.add(name)
    return name


def _text_token(token, raw):
    if token.kind not in _TEXT_TOKENS:
        if (token.kind != "payload" or token.meta.get("attachment")
                or token.meta.get("encoding") in {"binary", "base64"}
                or not token.meta.get("content_type", "").startswith("text/")):
            return False
    content = raw.read(raw.start + token.span.offset, token.span.length)
    if len(content) != token.span.length:
        return False
    # Packed leaves can split a Unicode scalar. The parser supplies the header
    # and MIME classifications; keep their high octets in the char array.
    return all(b in (9, 10, 13) or (32 <= b and b != 127) for b in content)


def install_document(bv, data):
    """Apply a verified email document to the EML view and its Raw backing."""
    artifact = normalize(data)
    if (artifact.schema, artifact.format, artifact.byte_exact) != (PARSE_TREE, "email", True):
        raise ValueError("Expected a byte-exact Email parse tree")
    raw = bv.file.raw
    if raw is None:
        raise ValueError("The EML view has no Raw backing")
    validate_input(raw, artifact)
    state = loaded_artifact(bv)
    if (state is not None and state.raw_source is None
            and replace(state.artifact, path=artifact.path) == artifact):
        if state.artifact.path != artifact.path:
            return annotate_views(bv, data)
        return artifact

    sections, symbols = set(), {"eml_message"}
    semantics = bn.SectionSemantics
    bv.define_auto_symbol(bn.Symbol(bn.SymbolType.DataSymbol, 0, "eml_message"))
    attachments = [row.span for row in artifact.overlays if row.kind == "attachment"]
    for row in email_structure(artifact):
        media = row.meta.get("content_type") or ""
        binary_part = row.kind == "mime_part" and bool(media) and not media.startswith(
            ("text/", "multipart/", "message/")
        )
        binary_transfer = row.kind == "transfer_payload" and (
            row.meta.get("encoding") == "base64" or
            any(a.offset <= row.span.offset and row.span.end <= a.end for a in attachments)
        )
        writable = row.kind == "attachment" or binary_part or binary_transfer
        section_name = _unique(f"{row.kind}_{row.name}", sections)
        section_kind = (semantics.ReadWriteDataSectionSemantics if writable
                        else semantics.ReadOnlyDataSectionSemantics)
        bv.add_auto_section(section_name, row.span.offset, row.span.length, section_kind)
        label = "eml_body" if row.kind == "body" else section_name
        bv.define_auto_symbol(bn.Symbol(bn.SymbolType.DataSymbol, row.span.offset, _unique(label, symbols)))

    for header in artifact.overlays:
        if header.kind == "header" and header.span.length:
            name = _unique(f"hdr_{header.name}", symbols)
            bv.define_auto_symbol(bn.Symbol(bn.SymbolType.DataSymbol, header.span.offset, name))

    # Binary Ninja 6 calls the non-user data variable API define_data_var.
    define = getattr(bv, "define_auto_data_var", None) or bv.define_data_var
    char, octet = bn.Type.char(), bn.Type.int(1, False)
    for token in artifact.tokens:
        element = char if _text_token(token, raw) else octet
        define(token.span.offset, bn.Type.array(element, token.span.length))

    return annotate_views(bv, data)


class EmlView(bn.BinaryView):
    name = "EML"
    long_name = "Silmaril Email (RFC 5322 / MIME)"

    def __init__(self, data):
        super().__init__(file_metadata=data.file, parent_view=data)
        self._wire_size = data.length
        self._mapped_wire = False

    @classmethod
    def is_valid_for_data(cls, data):
        try:
            size = data.length
            if size <= 0:
                return False
            wire = bytes(data.read(data.start, min(size, _PROBE_LIMIT)))
            if not wire or wire.startswith(_BINARY_MAGIC):
                return False
            if Path(_filename(data)).suffix.lower() == ".eml":
                return True
            separator = _SEPARATOR.search(wire)
            if separator is None and (len(wire) < size or not wire.endswith(b"\n")):
                return False
            header = wire[:separator.start()] if separator else wire
            if b"\x00" in header:
                return False
            lines = header.splitlines()
            return bool(lines and _FIELD.match(lines[0]) and all(
                line.startswith((b" ", b"\t")) or _FIELD.match(line) for line in lines
            ))
        except Exception:
            return False

    def perform_get_address_size(self):
        return 8

    def perform_is_executable(self):
        return False

    def init(self):
        if self._mapped_wire:
            return True
        if self._wire_size:
            self.add_auto_segment(0, self._wire_size, 0, self._wire_size, bn.SegmentFlag.SegmentReadable)
        self._mapped_wire = True
        if self.parse_only:
            return True
        try:
            data = _initial_document.get()
            if data is None:
                data = _sidecar(self)
            if data is None:
                configured = bn.Settings().get_string(SETTING, self)
                data = run_view(self, configured, format="email")
            install_document(self, data)
        except Exception as exc:
            # Binary Ninja invokes init while opening the file. A failed optional
            # analysis must still leave a readable custom view.
            bn.log_warn(f"Silmaril EML: {exc}")
        return True


def register_eml_view():
    if EmlView.name not in bn.BinaryViewType:
        EmlView.register()
    return bn.BinaryViewType[EmlView.name]


def open_email(path, document):
    """Open a native EML view with the document already selected by the caller."""
    view_type = register_eml_view()
    token = _initial_document.set(document)
    try:
        return view_type.open(str(path))
    finally:
        _initial_document.reset(token)

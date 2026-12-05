"""CIndex parser over the captured bytes. Cursors stay inside this adapter."""

from collections import Counter
from ctypes.util import find_library

from capture import SourceMap
from model import Call, Function, Inventory

PARSER = "libclang-cindex/cpp-output/v1"
VIRTUAL_TU = "translation-unit.i"


def parse(data, capture, library=None):
    from clang import cindex as cx

    if not cx.Config.loaded:
        cx.Config.set_library_file(library or find_library("clang-19") or "libclang.so")
    elif library and library != cx.Config.library_file:
        raise ValueError("libclang is already loaded from another location")
    clang = cx.conf.lib
    version = clang.clang_getClangVersion
    version.argtypes = []
    version.restype = cx._CXString
    version.errcheck = cx._CXString.from_result
    compiler = capture["compiler"]
    args = ["-x", "cpp-output", f"--target={compiler['target']}",
            f"-std={compiler['standard']}", *compiler.get("parserArguments", [])]
    unit = cx.Index.create().parse(VIRTUAL_TU, args=args, unsaved_files=[(VIRTUAL_TU, data)])
    if any(inclusion.depth > 0 for inclusion in unit.get_includes()):
        raise ValueError("expected a self-contained preprocessed TU")
    mapping = SourceMap(data, capture)

    def locate(loc):
        if loc.file is None:
            return None
        if loc.file.name != VIRTUAL_TU:
            raise ValueError(f"expected a single preprocessed TU, found {loc.file.name}")
        return mapping.locate(loc.offset, loc.line, loc.column)

    diagnostics = [{"severity": d.severity, "message": d.spelling, "location": locate(d.location)}
                   for d in unit.diagnostics]
    errors = [d for d in diagnostics if d["severity"] >= cx.Diagnostic.Error]
    if errors:
        raise ValueError(f"libclang rejected the preprocessed TU: {errors[:5]}")

    K = cx.CursorKind
    definitions = [cursor for cursor in unit.cursor.get_children()
                   if cursor.kind == K.FUNCTION_DECL and cursor.is_definition()]

    def function(cursor, definition):
        location = locate(cursor.location)
        symbol = cursor.spelling
        link_name = cursor.mangled_name or symbol
        if definition:
            node_id = f"fn:{location['offset']:016x}"
        elif location:
            node_id = f"decl:{location['offset']:016x}"
        else:
            node_id = f"implicit:{link_name}"
        return Function(node_id, symbol, cursor.linkage.name.lower(), link_name, location, definition)

    def declaration_key(cursor):
        canonical = cursor.canonical
        loc = canonical.location
        return (loc.offset if loc.file is not None else None, canonical.spelling)

    functions = {}
    by_declaration = {}
    for cursor in definitions:
        definition = function(cursor, True)
        if definition.id in functions:
            raise ValueError(f"duplicate function coordinate: {definition.id}")
        functions[definition.id] = definition
        by_declaration[declaration_key(cursor)] = definition.id

    def designator(operand):
        while operand is not None:
            if operand.kind == K.DECL_REF_EXPR:
                return operand.referenced
            if operand.kind == K.MEMBER_REF_EXPR:
                return operand.referenced
            if operand.kind not in (K.PAREN_EXPR, K.UNEXPOSED_EXPR, K.UNARY_OPERATOR):
                break
            children = list(operand.get_children())
            if len(children) != 1:
                break
            if operand.kind == K.UNARY_OPERATOR:
                first = next(operand.get_tokens(), None)
                if first is None or first.spelling not in ("&", "*"):
                    break
            operand = children[0]
        return None

    def target(reference):
        canonical = reference.canonical
        key = declaration_key(reference)
        if key in by_declaration:
            return by_declaration[key]
        declaration = function(canonical, False)
        existing = functions.setdefault(declaration.id, declaration)
        if existing != declaration:
            raise ValueError(f"duplicate declaration coordinate: {declaration.id}")
        return declaration.id

    calls = []
    for cursor in definitions:
        caller = functions[by_declaration[declaration_key(cursor)]]
        observed = Counter()
        for parameter in cursor.get_arguments():
            if parameter.type.get_canonical().kind == cx.TypeKind.POINTER:
                observed["pointer-parameter"] += 1
        # Visit every descendant once, including nested call expressions.
        stack = list(reversed(list(cursor.get_children())))
        ordinals = Counter()
        while stack:
            node = stack.pop()
            kind = node.kind
            children = list(node.get_children())
            stack.extend(reversed(children))
            if kind == K.CALL_EXPR:
                location = locate(node.location)
                if location is None:
                    raise ValueError(f"call location unavailable in {caller.symbol}")
                offset = location["offset"]
                ordinal = ordinals[offset]
                ordinals[offset] += 1
                operand = children[0] if children else None
                ref = designator(operand)
                callee = target(ref) if ref is not None and ref.kind == K.FUNCTION_DECL else None
                calls.append(Call(caller.id, f"call:{offset:016x}:{ordinal:08x}", location,
                                  operand.kind.name if operand is not None else "missing",
                                  ref.spelling if ref is not None else None, callee))
            elif kind in (K.ASM_STMT, K.MS_ASM_STMT):
                observed["inline-assembly"] += 1
            elif kind == K.DECL_REF_EXPR:
                ref = node.referenced
                if ref is not None and ref.kind == K.VAR_DECL:
                    if (ref.linkage in (cx.LinkageKind.INTERNAL, cx.LinkageKind.EXTERNAL)
                            or ref.storage_class == cx.StorageClass.STATIC):
                        observed["nonlocal-object-reference"] += 1
        caller.observed = dict(sorted(observed.items()))
    return Inventory(functions, calls, f"{PARSER}/{version()}", diagnostics)

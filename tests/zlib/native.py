import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

from clang.cindex import CursorKind as C, Index, TypeKind as K

PINS = {
    "1.4": "02dd159783677a749c04adbdd02b55b8a2bcc7e054f51b76b549199a916ad584",
    "1.3.1": "9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23",
}
FLAGS = ["-std=gnu11", "-DHAVE_UNISTD_H", "-D_LARGEFILE64_SOURCE=1"]
PUBLIC = "Silmaril.Formats.Compression.Zlib.Native"
PRIVATE = PUBLIC + ".V1_4.Linux64"
RECORDS = {
    "z_stream_s": "z_stream", "gz_header_s": "gz_header", "gzFile_s": "gzFile_s",
    "ct_data_s": "ct_data", "tree_desc_s": "tree_desc",
    "static_tree_desc_s": "static_tree_desc", "internal_state": "deflate_state",
    "config_s": "config", "gz_state": "gz_state", "code": "code",
    "inflate_state": "inflate_state",
}
UNIONS = {"fc": "CtFreqCode", "dl": "CtDadLen"}
SCALARS = {
    K.UCHAR: "UInt8", K.USHORT: "UInt16", K.UINT: "UInt32", K.INT: "Int32",
    K.ULONG: "(CLayout.Ranked .unsignedLong UInt64)",
    K.LONG: "(CLayout.Ranked .long Int64)", K.CHAR_S: "(CLayout.Ranked .char Int8)",
    K.VOID: "Void",
}


def lean_type(t, public):
    t = t.get_canonical()
    k = t.kind
    if k == K.POINTER:
        name = f"(TypedPtr {lean_type(t.get_pointee(), public)})"
    elif k == K.CONSTANTARRAY:
        name = f"(Vector {lean_type(t.element_type, public)} {t.element_count})"
    elif k == K.FUNCTIONPROTO:
        args = [lean_type(a, public) for a in t.argument_types()]
        result = t.get_result()
        args.append("Unit" if result.kind == K.VOID else lean_type(result, public))
        name = "(" + " → ".join(args) + ")"
    elif k == K.RECORD:
        tag = t.get_declaration().spelling
        name = PUBLIC + ".internal_state" if public and tag == "internal_state" else RECORDS[tag]
    elif k == K.ENUM:
        name = t.get_declaration().spelling
    else:
        name = SCALARS[k]
    return f"(Const {name})" if t.is_const_qualified() else name


def pointer(t):
    t = t.get_canonical()
    if t.kind == K.POINTER:
        return "direct"
    if t.kind == K.RECORD:
        nested = any(pointer(f.type) != "free" for f in t.get_fields())
    elif t.kind == K.CONSTANTARRAY:
        nested = t.element_count > 0 and pointer(t.element_type) != "free"
    elif t.kind in SCALARS or t.kind == K.ENUM:
        nested = False
    else:
        raise ValueError(t.spelling)
    return "indirect" if nested else "free"


def compile_checks(root, lines, extra=(), compilers=("gcc", "clang")):
    for compiler in compilers:
        subprocess.run([compiler, *FLAGS, *extra, "-Werror", "-fsyntax-only", "-x", "c", "-"],
                       input="\n".join(lines), cwd=root, text=True, check=True)


def alternate_profiles(index, root, lean):
    for abi, target, compilers in [
        ("i386SysV", "-m32", ("gcc", "clang")),
        ("win64", "--target=x86_64-w64-windows-gnu", ("clang",)),
    ]:
        flags = ["-DZ_SOLO", target]
        unit = index.parse(str(root / "zlib.h"), args=["-x", "c", *FLAGS, *flags])
        if any(d.severity >= d.Error for d in unit.diagnostics):
            raise ValueError(list(unit.diagnostics))
        types = {d.spelling: d.type for d in unit.cursor.get_children() if d.kind == C.TYPEDEF_DECL}
        c = ['#include "zlib.h"']
        for name in ["z_stream", "gz_header"]:
            t = types[name].get_canonical()
            size, align = t.get_size(), t.get_align()
            c.append(f'_Static_assert(sizeof({name}) == {size} && _Alignof({name}) == {align}, "{abi}");')
            layout = f"({name}.layout ScalarABI.Target.{abi})"
            lean.append(f"#guard {layout}.field.toPair == ({size}, {align})")
            for f in t.get_fields():
                offset = f.get_field_offsetof() // 8
                c.append(f'_Static_assert(__builtin_offsetof({name}, {f.spelling}) == {offset}, "{abi}");')
                lean.append(f"#guard {layout}.offset {name}.field.«{f.spelling}» == {offset}")
        compile_checks(root, c, flags, compilers)


def check(version, root):
    public_only = version == "1.3.1"
    scope = PUBLIC if public_only else PRIVATE
    lean = [f"module\nimport {scope}.Thms\nmeta import {scope}.Defs\nnamespace {scope}"]
    if not public_only:
        lean.extend([f'#guard ZLIB_VERSION == "{version}"',
                     f'#guard archiveSha256 == "{PINS[version]}"',
                     f'#guard buildFlags == {json.dumps(FLAGS)}',
                     '#guard ZLIB_VERNUM == 0x1400'])
    sources = [root / "zlib.h"] if public_only else sorted(root.glob("*.c"))
    seen = set()
    counts = dict(struct=0, union=0, enum=0, typedef=0, member=0, code=0)
    index = Index.create()
    for path in sources:
        unit = index.parse(str(path), args=["-x", "c", *FLAGS])
        for diag in unit.diagnostics:
            if diag.severity >= diag.Error:
                raise ValueError(diag)
        c = [f'#include "{path.name}"', '#include <stddef.h>']

        def require(expr):
            c.append(f'_Static_assert({expr}, "{expr}");')

        def geometry(ctype, name, t):
            size, align = t.get_size(), t.get_align()
            require(f"sizeof({ctype}) == {size} && _Alignof({ctype}) == {align}")
            lean.append(f"#guard (layoutOf {name}).toPair == ({size}, {align})")
            lean.append(f"example : pointerInfo {name} = .{pointer(t)} := by decide +kernel")
            if t.get_canonical().kind == K.POINTER:
                lean.append(f"example : PointerDefault {name} := inferInstance")

        def reflected(name, t):
            lean.append(f"example : PointerMeta.Full {name} ScalarABI.CScalar := inferInstance")
            lean.append(f"example {{A : Type}} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] : "
                        f"PointerMeta.FullIn abi {name} ScalarABI.CScalar := inferInstance")
            if pointer(t) == "free":
                lean.append(f"example : PointerFree {name} := inferInstance")
            lean.append(f"example : CReflect.CTypeLike {name} ScalarABI.CScalar := inferInstance")
            lean.append(f"example : CReflect.CTypeLikeIn ScalarABI.Target.x86_64SysV "
                        f"{name} ScalarABI.CScalar := inferInstance")

        def aggregate(ctype, name, t, union=False):
            counts["union" if union else "struct"] += 1
            geometry(ctype, name, t)
            reflected(name, t)
            rows, names, infos = [], [], []
            for i, f in enumerate(t.get_fields()):
                counts["member"] += 1
                field = f.spelling
                names.append(field)
                slot = f"__typeof__((({ctype} *)0)->{field})"
                if f.is_bitfield() or f.get_field_offsetof() % 8:
                    raise ValueError(field)
                offset = f.get_field_offsetof() // 8
                size, align = f.type.get_size(), f.type.get_align()
                rows.append((offset, size, align))
                infos.append(pointer(f.type))
                require(f"offsetof({ctype}, {field}) == {offset}")
                require(f"sizeof({slot}) == {size} && _Alignof({slot}) == {align}")
                if name == "ct_data":
                    ty = UNIONS[field]
                    aggregate(slot, ty, f.type, union=True)
                else:
                    require(f"__builtin_types_compatible_p({slot}, {f.type.get_canonical().spelling})")
                    ty = lean_type(f.type, name == "z_stream")
                if union:
                    lean.append(f"example : {name}.reflectedArms.Fields {i} = {ty} := rfl")
                else:
                    lean.append(f"example : (CReflect.StructLike.fields {name}).type "
                                f"{name}.field.«{field}» = {ty} := rfl")
                    lean.append(f"#guard {name}.field.«{field}».val == {i}")
            lean.append(f"#guard ({name}.record.defaultLayout.rows.map "
                        f"fun r => (r.span.start, r.span.length, r.align)) == {rows}")
            slots = f"(CReflect.shapeOf {name}).variants" if union else f"CReflect.StructLike.fields {name}"
            lean.append(f"#guard (let s := {slots}; List.ofFn fun i => s.name (s.fromFin i)) "
                        f"== {json.dumps(names)}")
            if not union:
                fields = f"(PointerMeta.fields {name} (0 : Fin 1))"
                for group in ["direct", "indirect", "either", "unknown"]:
                    indices = [i for i, info in enumerate(infos)
                               if info == group or (group == "either" and info != "free")]
                    lean.append(f"example : {fields}.{group}.map Fin.val = {indices} := by decide +kernel")

        for decl in unit.cursor.get_children():
            if decl.kind not in (C.STRUCT_DECL, C.UNION_DECL, C.ENUM_DECL, C.TYPEDEF_DECL):
                continue
            file = Path(decl.location.file.name)
            if file.parent != root or not decl.is_definition() or decl.get_usr() in seen:
                continue
            t = decl.type
            if t.get_size() < 0:
                continue
            seen.add(decl.get_usr())
            name = decl.spelling
            if decl.kind == C.TYPEDEF_DECL:
                counts["typedef"] += 1
                ty = lean_type(t, file.name in ("zlib.h", "zconf.h"))
                require(f"__builtin_types_compatible_p({name}, {t.get_canonical().spelling})")
                lean.append(f"example : {name} = {ty} := rfl")
                geometry(name, name, t)
            elif decl.kind == C.ENUM_DECL:
                counts["enum"] += 1
                geometry(name, name, t)
                reflected(name, t)
                require(f"__builtin_types_compatible_p({name}, unsigned int)")
                values = list(decl.get_children())
                lean.append(f"#guard CEnum.Ordinal.count {name} == {len(values)}")
                for i, v in enumerate(values):
                    counts["code"] += 1
                    require(f"{v.spelling} == {v.enum_value}")
                    lean.append(f'#guard CEnum.nameAt {name} {i} == "{v.spelling}"')
                    lean.append(f"#guard (CEnum.codeAt {name} {i} : UInt32) == {v.enum_value}")
            elif decl.kind == C.STRUCT_DECL:
                aggregate(t.spelling, RECORDS[name], t)
                lean.append(f"example : {name} = {RECORDS[name]} := rfl")
            else:
                raise ValueError(name)
        for alias in ["z_off_t", "z_off64_t"]:
            require(f"__builtin_types_compatible_p({alias}, long)")
        require("__builtin_types_compatible_p(Z_U4, unsigned int)")
        if path.name == "crc32.c":
            require("__builtin_types_compatible_p(Z_U8, unsigned long)")
        if not public_only:
            require("ZLIB_VERNUM == 0x1400")
        compile_checks(root, c)
    expected = (3, 0, 0, 22, 30, 0) if public_only else (11, 2, 3, 43, 172, 39)
    if tuple(counts.values()) != expected:
        raise ValueError(counts)
    for alias in ["z_off_t", "z_off64_t"]:
        lean.append(f"example : {alias} = CLayout.Ranked .long Int64 := rfl")
    lean.append("example : Z_U4 = UInt32 := rfl")
    if not public_only:
        lean.append("example : Z_U8 = CLayout.Ranked .unsignedLong UInt64 := rfl")
        alternate_profiles(index, root, lean)
        compile_checks(root, [
            '#include "deflate.h"',
            '_Static_assert(sizeof(z_stream) == 112, "stream size");',
            '_Static_assert(!__builtin_types_compatible_p(__typeof__(((z_stream *)0)->next_in),'
            ' Bytef *), "const target");',
            '_Static_assert(sizeof(deflate_state) == 5992, "non-stock deflate size");',
        ], ["-DZLIB_CONST", "-DLIT_MEM", "-DZLIB_DEBUG"])
    probe = root / "Probe.lean"
    probe.write_text("\n".join(lean) + f"\nend {scope}\n")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(probe)], check=True)
    print(f"{version}: {len(sources)} translation units, {counts}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 tests/zlib/native.py path/to/zlib-VERSION.tar.gz")
    path = Path(sys.argv[1])
    version = next((v for v in PINS if path.name == f"zlib-{v}.tar.gz"), None)
    if version is None:
        raise SystemExit(f"Unrecognized zlib archive name: {path.name}")
    archive = path.read_bytes()
    digest = hashlib.sha256(archive).hexdigest()
    if digest != PINS[version]:
        raise SystemExit(f"{path.name}: expected SHA-256 {PINS[version]}, got {digest}")
    print(f"{path.name}: verified SHA-256 {digest}", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(directory, filter="data")
        check(version, Path(directory) / f"zlib-{version}")

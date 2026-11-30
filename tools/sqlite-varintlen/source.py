"""Project a typed unsigned shift test and signed counter loop from Clang JSON."""

from pathlib import Path
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "examples/sqlite-source-spec"))

from generate import (Rejected, ast, children, ctype, declaration, digest, fits,
                      require, source_span, without_void_zero)
from generate_timeout import profile_data

SYMBOL = "sqlite3VarintLen"
SOURCE_ARG = "../3.54.1/source/sqlite3.c"
TOPIC = "Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen"
FLAGS = (
    "-O2", "-fno-inline", "-g0", "-m64", "-march=x86-64", "-mtune=generic",
    "-fPIC", "-fno-builtin", "-fno-lto", "-pthread",
    "-DSQLITE_THREADSAFE=1", "-DSQLITE_OMIT_LOAD_EXTENSION=1",
    "-DSQLITE_MAX_MMAP_SIZE=0", "-DSQLITE_DEFAULT_MMAP_SIZE=0",
)
STDIN_FLAGS = ("-std=gnu17", "-nostdinc", "-x", "c")


def match(node, kind, arity, ty=None, **attributes):
    require(node.get("kind") == kind and len(children(node)) == arity
            and (ty is None or ctype(node) == ty)
            and all(node.get(key) == value for key, value in attributes.items()),
            f"expected {kind} with type {ty} and attributes {attributes}")
    return children(node)


def ref(node, decl):
    match(node, "DeclRefExpr", 0, ctype(decl), valueCategory="lvalue")
    binding = node.get("referencedDecl", {})
    require(binding.get("id") == decl["id"] and binding.get("kind") == decl["kind"],
            "loop refers to a different binding")


def integer(node):
    match(node, "IntegerLiteral", 0, "int")
    value = int(node["value"])
    require(fits("i32", value), "literal outside signed int range")
    return value


def project(nodes, symbol):
    """Accept a for loop with this typed test, one increment and inert body."""
    node, params, _, stmts = declaration(nodes, symbol)
    u64 = "unsigned long long"
    require(node.get("storageClass") == "static" and len(params) == 1 and ctype(params[0]) == u64,
            "expected a static function of one unsigned long long")
    require(len(stmts) == 3, "expected declaration, loop and return")
    local, = match(stmts[0], "DeclStmt", 1)
    match(local, "VarDecl", 0, "int")
    require("storageClass" not in local, "expected an automatic local counter")
    init, condition_decl, test, inc, body = match(stmts[1], "ForStmt", 5)
    require(condition_decl == {}, "unexpected declaration in loop condition")
    dst, value = match(init, "BinaryOperator", 2, "int", opcode="=")
    ref(dst, local)
    start = integer(value)
    shifted, zero = match(test, "BinaryOperator", 2, "int", opcode="!=")
    while shifted.get("kind") == "ParenExpr":
        shifted, = match(shifted, "ParenExpr", 1, u64)
    lhs, count = match(shifted, "CompoundAssignOperator", 2, u64, opcode=">>=")
    for key in ("computeLHSType", "computeResultType"):
        require(ctype({"type": shifted[key]}) == u64, "shift promoted outside unsigned long long")
    ref(lhs, params[0])
    shift = integer(count)
    require(0 < shift < 64, "shift must make progress within the width")
    zero, = match(zero, "ImplicitCastExpr", 1, u64, castKind="IntegralCast")
    require(integer(zero) == 0, "loop test must compare the shifted value with zero")
    ctr, = match(inc, "UnaryOperator", 1, "int", opcode="++", isPostfix=True)
    ref(ctr, local)
    require(body.get("kind") == "CompoundStmt" and not without_void_zero(children(body)),
            "loop body must have only inert discards")
    result, = match(stmts[2], "ReturnStmt", 1)
    result, = match(result, "ImplicitCastExpr", 1, "int", castKind="LValueToRValue")
    ref(result, local)
    return node, start, shift


def profile_macros(macros):
    lines = set(macros.decode().splitlines())
    for expected in ("NDEBUG 1", "assert(expr) (__ASSERT_VOID_CAST (0))", "__x86_64__ 1",
                     "__LP64__ 1", "__STDC_VERSION__ 201710L", "__CHAR_BIT__ 8",
                     "__SIZEOF_INT__ 4", "__SIZEOF_LONG_LONG__ 8"):
        require(f"#define {expected}" in lines, f"expected diagnostic macro: {expected}")
    require(not any(re.match(r"#define SQLITE_DEBUG(?:\s|$)", line) for line in lines),
            "SQLITE_DEBUG must be absent")


def expanded_definition(pp):
    text = pp.decode()
    match = list(re.finditer(r"(?ms)^static int sqlite3VarintLen\([^\n]*\)\s*\{.*?^\}", text))
    require(len(match) == 1, "expected one preprocessed sqlite3VarintLen definition")
    prefix = text[:match[0].start()]
    aliases = []
    for name in ("sqlite_uint64", "u64"):
        decls = re.findall(rf"(?m)^[ \t]*typedef [^;\n]+ {name};$", prefix)
        require(len(decls) == 1, f"expected one preprocessed {name} alias")
        aliases.append(" ".join(decls[0].split()))
    return "\n".join([*aliases, " ".join(match[0][0].split())]).encode()


def collect(build, source_path):
    cwd = build / "no-inline"
    source = (cwd / SOURCE_ARG).read_bytes()
    require(source == (ROOT / source_path).read_bytes(), "staged amalgamation differs")
    profiles, definitions = {}, {}
    for profile, command in (("gcc", "gcc"), ("clang", "clang-19")):
        compiler = shutil.which(command)
        require(compiler is not None, f"missing {command}")
        info, macros, pp = profile_data(compiler, cwd, FLAGS, SOURCE_ARG)
        profile_macros(macros)
        profiles[profile] = {**info, "driverSha256": digest(Path(compiler).resolve().read_bytes()),
                             "macrosSha256": digest(macros)}
        definitions[profile] = expanded_definition(pp)
    definition = definitions["clang"]
    require(definitions["gcc"] == definition, "GCC and Clang definitions differ")
    node, start, shift = project(ast("clang-19", cwd, FLAGS, SOURCE_ARG, SYMBOL), SYMBOL)
    _, start_pp, shift_pp = project(ast("clang-19", cwd, STDIN_FLAGS, "-", SYMBOL, data=definition), SYMBOL)
    require((start, shift) == (start_pp, shift_pp), "typed projection differs after preprocessing")
    span = source_span(node, source, SOURCE_ARG, SYMBOL)
    require(b"assert( i<10 );" in source[span[0]:span[1]], "original assertion changed")
    return {
        "source": source_path, "sourceSha256": digest(source), "flags": list(FLAGS), "profiles": profiles,
        "definitionBytes": list(span), "preprocessedDefinitionSha256": digest(definition),
        "typedProjection": {"initial": start, "shift": shift},
    }


def render(pin):
    start, stop = pin["definitionBytes"]
    tree = pin["typedProjection"]
    return f"""module

public import Silmaril.Compiler.C.PureSpec.ShiftCountLoop.Defs

/-! Generated by tools/sqlite-varintlen/source.py. -/

@[expose] public section

namespace {TOPIC}

def program : ShiftCountLoop.Program :=
  ⟨{tree['initial']}, {tree['shift'] - 1}⟩

/-- The initial count plus one for every nonzero result of an unsigned
right shift by {tree['shift']} bits. -/
def sqlite3VarintLen (v : Int) : Int :=
  {tree['initial']} + Int.ofNat (program.increments v.toNat)

def contract : Contract where
  symbol := "{SYMBOL}"
  source := ⟨"{pin['source']}",
    "{pin['sourceSha256']}", {start}, {stop},
    "{pin['profiles']['clang']['preprocessedSha256']}"⟩
  signature := ⟨[.u64], .i32⟩
  result := fun | [v] => sqlite3VarintLen v | _ => 0

end {TOPIC}
"""


def rejection_probes(build):
    cwd = build / "no-inline"
    for body in (
        "int i; for(i=1; (v >>= 0)!=0; i++) {} return i;",
        "int i; for(i=1; (v >>= 7)!=0; i++) { (void)v; } return i;",
        "int i; for(i=1; (v >>= 7)!=0; i++) { check(i); } return i;",
        "int i; for(i=1; (v >>= 7)!=1; i++) {} return i;",
        "int i, j; for(i=1; (v >>= 7)!=0; j++) {} return i;",
    ):
        src = f"extern void check(int); static int probe(unsigned long long v) {{ {body} }}".encode()
        try:
            project(ast("clang-19", cwd, STDIN_FLAGS, "-", "probe", data=src), "probe")
        except Rejected:
            continue
        raise ValueError(f"unsupported typed loop was accepted: {body}")
    for compiler in ("gcc", "clang-19"):
        _, macros, _ = profile_data(compiler, cwd, FLAGS, SOURCE_ARG)
        for changed in (macros.replace(b"#define NDEBUG 1\n", b""), macros + b"#define SQLITE_DEBUG 1\n"):
            try:
                profile_macros(changed)
            except Rejected:
                continue
            raise ValueError(f"{compiler}: altered assertion profile was accepted")

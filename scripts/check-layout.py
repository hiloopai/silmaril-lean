"""Check library ownership, private imports and file pins in one source walk.

Only grep candidates go to stdout (see check-layout.sh).
"""

from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import re
import runpy
import sys
import tomllib


# Private imports may refer only to the importing module's region and topic.
PRIVATE_IMPORT = re.compile(
    r"\n(?:public )?(?:meta )?import (?:all )?(Silmaril\.(?:Proofs|Raw)\.[A-Za-z0-9_.]+)"
)


def topic(module):
    name = re.sub(r"^Silmaril\.(?:Proofs\.|Raw\.)?", "", module)
    return name.split(".")[:2]


def compile_globs(globs):
    # A.* covers A and its descendants. A.+ covers only descendants.
    exact = set()
    prefixes = []
    for g in globs:
        if g.endswith((".*", ".+")):
            prefixes.append(g[:-1])
        if not g.endswith(".+"):
            exact.add(g.removesuffix(".*"))
    return exact, tuple(prefixes)


def sources():
    # Use scandir's type information instead of an extra lstat per directory.
    # Include untracked files and propagate directory errors as before.
    stack = ["Silmaril"]
    while stack:
        children = []
        with os.scandir(stack.pop()) as entries:
            for entry in entries:
                if entry.name.endswith(".lean"):
                    yield entry.path
                if entry.is_dir(follow_symlinks=False):
                    children.append(entry.path)
        stack.extend(reversed(children))


def check_owner(path, libs):
    module = os.path.splitext(path)[0].replace(os.sep, ".")
    owners = [n for n, (exact, prefixes) in libs.items() if module in exact or module.startswith(prefixes)]
    if len(owners) == 1:
        return 0
    print(f"error: {path} is matched by {owners or 'no'} library globs in lakefile.toml", file=sys.stderr)
    return 1


def check_source(path):
    errors = []
    with open(path, "rb", buffering=0) as source:
        data = source.read()
    # grep -r does not follow links. Keep its original byte-level prefilter.
    grep = (b"axiom " in data or b"native_decide" in data) and not os.path.islink(path)
    # The standalone pin scan reads every source as text, including non-matches.
    try:
        text = data.decode()
    except UnicodeDecodeError as error:
        errors.append(f"error: {path}: {error}")
        text = data.decode(errors="replace")
    # Prefix a newline so the same literal LF anchor works on the first line.
    for dep in PRIVATE_IMPORT.findall("\n" + text):
        if topic(dep) != topic(path.removesuffix(".lean").replace(os.sep, ".")):
            errors.append(f"{path}: imports {dep} from another topic; import its Thms header instead")
    return path, errors, grep, "blake3_pages_def" in text


def main():
    # Each Silmaril module must match exactly one of these libraries' globs.
    with open("lakefile.toml", "rb") as lakefile:
        libraries = tomllib.load(lakefile)["lean_lib"]
    libs = {
        lib["name"]: compile_globs(lib["globs"]) for lib in libraries
        if lib["name"] in ("Silmaril", "SilmarilSpecTec", "SilmarilSpecTecMeta",
                           "SilmarilWasiWit", "SilmarilWasmProject", "SilmarilLogicGraphData")
    }
    bad = check_owner("Silmaril.lean", libs)
    pin_files = []
    # Batch paths, not file contents. Consume results in walk order so only
    # the parent writes diagnostics and the NUL-delimited stream for grep.
    with ProcessPoolExecutor(max_workers=4) as pool:
        for path, errors, candidate, pin in pool.map(check_source, sources(), chunksize=128):
            bad |= check_owner(path, libs)
            for error in errors:
                print(error, file=sys.stderr)
                bad = 1
            if candidate:
                sys.stdout.buffer.write(os.fsencode(path) + b"\0")
            if pin:
                pin_files.append(Path(path).absolute())

    # Lake does not track files read by blake3_pages_def. Recompute their pins
    # with the standalone reference, even for cached modules.
    reference = runpy.run_path("tests/crypto/blake3-paged/reference.py")
    reference["selftest"]()
    bad |= reference["check_pins"](pin_files)

    # These Wasm tests can reuse strict builds only while they are proof-only.
    graph, = (lib for lib in libraries if lib["name"] == "WasmIndirectGraphEntryTests")
    directory = Path(graph["srcDir"])
    fixtures = [directory / (root + ".lean") for root in graph["roots"]]
    if set(directory.rglob("*.lean")) != set(fixtures):
        raise SystemExit(f"error: {directory} fixtures differ from the Lake roots")
    effects = re.compile(r"#\w+|\b(?:IO|unsafe|(?:builtin_)?initialize|run_cmd|run_tac|run_elab|"
                         r"(?:elab|macro)(?:_rules)?|include_str|include_bytes|dbg_trace|logInfo|"
                         r"set_option|axiom|native_decide)\b")
    for p in fixtures:
        if match := effects.search(p.read_text()):
            raise SystemExit(f"error: {p} uses {match[0]} in a proof-only Lake fixture")
    raise SystemExit(bad)


if __name__ == "__main__":
    main()

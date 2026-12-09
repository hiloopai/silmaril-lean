#!/usr/bin/env python3
"""Print the golden WAT renderings and function bodies of a reference Wax binary.

Usage: golden.py WAX WASM_TOOLS FIXTURE.wat FEATURES

FEATURES is the explicit, comma-separated `wasm-tools validate --features` list the
fixture needs (no `all`).

For each defined function of FIXTURE.wat, prints:

* `text NAME`, then the function's instruction lines as the reference compiler
  (`WAX`, release v0.3.0) prints them with `-i wat -f wat --unfold`, with the
  function's own two-space indentation removed (header, locals and closing
  parenthesis dropped), then `end-text`;
* `bytes NAME HEX`: the function's instruction bytes in the reference compiler's
  binary (`--validate`; after the locals vector, without the final `end`);
* `standard NAME yes|no`: whether the rendering is unchanged by `--desugar`, that is,
  whether it uses no Wax extension of WAT (`(@type $a)` aliases, `@string`, …);
* `reader NAME same|differs`: whether `WASM_TOOLS parse`, an independent reader,
  turns the desugared rendering into the same instruction bytes. For a `standard`
  function this is a check of the reference rendering itself.

and then every `metadata.code.*` custom-section entry as `hint SECTION FUNC OFFSET HEX`.
The binary is validated with `WASM_TOOLS validate --features FEATURES`. The Lean tests
`Silmaril.Wasm.Wax.Full.Compile.Wat.Tests` check the renderer, resolver and encoder
against these lines.
"""
import subprocess
import sys
import tempfile


def leb(b, i):
    r = s = 0
    while True:
        x = b[i]
        i += 1
        r |= (x & 0x7F) << s
        s += 7
        if x < 0x80:
            return r, i


def sections(b):
    assert b[:8] == b"\0asm\1\0\0\0"
    i = 8
    while i < len(b):
        sid = b[i]
        n, j = leb(b, i + 1)
        yield sid, b[j:j + n]
        i = j + n


def name_of(p, i):
    n, i = leb(p, i)
    return p[i:i + n].decode(), i + n


def skip_valtype(b, j):
    t = b[j]
    if t in (0x63, 0x64):  # (ref null ht) / (ref ht)
        j += 1
        if b[j] in (0x62, 0x61):  # exact
            j += 1
        _, j = leb(b, j)
        return j
    return j + 1


def bodies_and_hints(b):
    imported = 0
    names, bodies, hints = {}, [], []
    for sid, p in sections(b):
        if sid == 2:
            raise AssertionError("fixtures import nothing")
        if sid == 10:
            n, i = leb(p, 0)
            for _ in range(n):
                size, i = leb(p, i)
                body = p[i:i + size]
                i += size
                groups, j = leb(body, 0)
                for _ in range(groups):
                    _, j = leb(body, j)
                    j = skip_valtype(body, j)
                assert body[-1] == 0x0B
                bodies.append(body[j:-1])
        elif sid == 0:
            nm, i = name_of(p, 0)
            if nm == "name":
                while i < len(p):
                    sub = p[i]
                    size, i = leb(p, i + 1)
                    if sub == 1:
                        k, j = leb(p, i)
                        for _ in range(k):
                            idx, j = leb(p, j)
                            names[idx], j = name_of(p, j)
                    i += size
            elif nm.startswith("metadata.code."):
                k, i = leb(p, i)
                for _ in range(k):
                    f, i = leb(p, i)
                    m, i = leb(p, i)
                    for _ in range(m):
                        off, i = leb(p, i)
                        size, i = leb(p, i)
                        hints.append((nm, f, off, p[i:i + size].hex()))
                        i += size
    named = [(names.get(imported + k, str(imported + k)), body) for k, body in enumerate(bodies)]
    return named, hints


def unfolded_functions(text):
    """Map each `(func $name …)` of the unfolded output to its instruction lines."""
    out, cur, lines = {}, None, []
    for line in text.splitlines():
        if cur is None:
            if line.startswith("(func "):
                name = line.split()[1]
                assert name.startswith("$")
                cur, lines = name[1:], []
        elif line == ")":
            out[cur] = lines
            cur = None
        elif line.startswith("  (local "):
            continue
        else:
            assert line.startswith("  "), line
            lines.append(line[2:])
    return out


def main():
    wax, wasm_tools, fixture, features = sys.argv[1:5]
    assert "all" not in features.split(",")
    def unfold(*extra):
        return subprocess.run([wax, "-X", "custom-descriptors", "-i", "wat", "-f", "wat",
                               "--unfold", *extra, fixture],
                              check=True, capture_output=True, text=True).stdout
    text = unfold()
    desugared = unfold("--desugar")
    with tempfile.TemporaryDirectory() as d:
        out = d + "/out.wasm"
        subprocess.run([wax, "-X", "custom-descriptors", "--validate", fixture, "-o", out],
                       check=True, capture_output=True)
        subprocess.run([wasm_tools, "validate", "--features", features, out], check=True)
        ref = open(out, "rb").read()
        unfolded = d + "/unfolded.wat"
        open(unfolded, "w").write(desugared)
        reread = d + "/reread.wasm"
        subprocess.run([wasm_tools, "parse", unfolded, "-o", reread], check=True)
        subprocess.run([wasm_tools, "validate", "--features", features, reread], check=True)
        other = open(reread, "rb").read()
    funcs = unfolded_functions(text)
    plain = unfolded_functions(desugared)
    named, hints = bodies_and_hints(ref)
    other_bodies = dict(bodies_and_hints(other)[0])
    for name, body in named:
        print(f"text {name}")
        for line in funcs[name]:
            print(line)
        print("end-text")
        print(f"bytes {name} {body.hex()}")
        print(f"standard {name} {'yes' if plain.get(name) == funcs[name] else 'no'}")
        print(f"reader {name} {'same' if other_bodies.get(name) == body else 'differs'}")
    for nm, f, off, payload in hints:
        print(f"hint {nm} {f} {off} {payload}")


if __name__ == "__main__":
    main()

# Wax wasmoo runtime differential lane

`tests/wax-full/wasmoo-differential.py` is an opt-in regression runner for the
46 upstream `test/wasmoo/wax/*.wax` runtime inputs. It downloads the source
archive into the local `SIL_TOOLS` cache and never copies the corpus into this
repository. The source is from ocsigen/wax commit
[`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`](https://github.com/ocsigen/wax/commit/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
the full commit behind the v0.3.0 repository pin. The archive SHA-256 is
`b0bef84cf254480652ae666f02f7b66c46d177d6091a83ed80e0d9b4ecfd3b06`.

The runner is not part of `make check` or a workflow. Run it after building
`wax-full-lean`.

```sh
tools/wasm-tools/tests/fetch-pins.sh wasm-tools
python3 -I tests/wax-full/harness.py fetch
python3 -I tests/wax-full/wasmoo-differential.py fetch
lake build wax-full-lean
python3 -I tests/wax-full/wasmoo-differential.py run \
  --compiler .lake/build/bin/wax-full-lean
```

The default reference and wasm-tools paths are the same pinned cache paths used
by the existing Wax harness. Override them with `--reference`, `--wasm-tools`,
and `SIL_TOOLS` when reproducing the run elsewhere. The runner requires
executable files at those paths and treats a missing or mismatched tool as a
failure.

Every input is compiled twice with `wasi=false` and `wasi=true`. Both compilers
also receive the fixed upstream wasmoo specialization used by the upstream
corpus builder.

```text
-D ocaml_version=5.2.0
-D effects=cps -D cps=false -D jspi=false -D native=true -D oxcaml=false
```

For accepted binaries the runner validates the reference and candidate with
wasm-tools, compares all non-custom WebAssembly sections, and emits each
compiler's `-f wat --desugar` output. The WAT is parsed, reassembled, and
validated with wasm-tools. Custom sections are excluded from binary equality.

The pinned baseline has these expected candidate rejections. Each entry is
guarded by mode and becomes a failure if it starts accepting. Any new
candidate rejection also fails the run.

| Input | Modes | Baseline reason |
| --- | --- | --- |
| `array`, `bigstring`, `compare`, `effect`, `hash`, `obj` | both | statement dispatch/match |
| `bigarray` | `wasi=true` | statement dispatch/match |
| `jslib` | `wasi=false` | statement dispatch/match |
| `io`, `unix` | both | while body-local scope in the step |

The current run records 30 matching and 9 expected-difference observations for
`wasi=false`, and 29 matching and 9 expected-difference observations for
`wasi=true`. Seven false-mode and eight true-mode accepted cases have WAT
reassembly skips because wasm-tools 1.262.0 cannot parse valid reference WAT
containing the legacy `do` operator or an empty conditional-only module. The
reference and candidate binaries for those cases are still validated, and the
skip list fails closed if a listed WAT starts parsing. An unlisted WAT failure
is a hard failure.

The runner does not execute the generated modules. Runtime execution needs the
wasmoo host and its external OCaml runtime support, which are outside the
compiler differential contract. The two mode-specific source conditionals
are still resolved during compilation, and every source file is included in
both runs.

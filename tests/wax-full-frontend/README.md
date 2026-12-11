# Wax full front end: differential check

This directory reproduces the accept/reject comparison between the full-layer Wax front end
(`Silmaril.Wasm.Wax.Full`: strict UTF-8 decoding, the lexer and the parser) and the reference
compiler, `wax` 0.3.0. The front end is described in
[docs/projects/wasm/wasm-wax-full.md](../../docs/projects/wasm/wasm-wax-full.md).

It is a manual check: it needs the network and is not part of `make check`. It belongs to the
full front end only, and is separate from the Wax conformance and corpus tooling.

```sh
tests/wax-full-frontend/differential.sh            # from the repository root
SEED=2 MUTATIONS=10000 tests/wax-full-frontend/differential.sh
```

## Pins

- **Reference sources:** [ocsigen/wax](https://github.com/ocsigen/wax) at commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (tag `v0.3.0`). Its `test/` tree supplies the
  corpus.
- **Reference binary:** `wax-linux-x86_64` from the `v0.3.0` release, SHA-256
  `b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed`. Both are checked
  before use.

`wax format` is the oracle. It parses and pretty-prints without typing, so its exit status is
the parser's accept/reject verdict.

## Inputs

Everything is generated under `$WAX_FRONTEND_WORK` (default `/tmp/wax-full-frontend`). Nothing
is stored in the repository.

| List | Contents |
| --- | --- |
| `upstream` | Every `.wax` file under upstream `test/`. |
| `cram` | Every `.wax` heredoc of the upstream cram tests (`extract_cram.py`). |
| `decompiled` | Every upstream `.wat` that the binary converts to Wax. |
| `mutated` | `MUTATIONS` token mutations of the three lists above (`mutate.py`, seeded). |
| `fragments` | `FRAGMENTS` byte-level lexical fragments (`fragments.py`, seeded). Each is placed bare, in a string, in a block comment, in an expression or in a character literal. |

## Verdicts

- **`parse` mode** (`Driver.lean parse`, which runs decoding, lexing and parsing): the verdict must
  equal the binary's on every file.
- **`lex` mode** (`Driver.lean lex`, which runs decoding and lexing only): the lexer must
  accept every file the binary accepts. It must reject every file the binary rejects with a
  lexical diagnostic. A syntax error says nothing about the lexer, so those files are counted
  as `unconstrained`.

`compare.py` prints the counts and every mismatch, and the script exits non-zero if there is
one.

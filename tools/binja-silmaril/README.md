# Silmaril for Binary Ninja Commercial

## macOS setup

Quit Binary Ninja before setup so it reads the new settings on launch. Run from the Silmaril checkout with Binary Ninja Commercial, Python 3.9 or later, and the repository's Lean toolchain available through Lake.

```sh
./tools/binja-silmaril/setup-macos.sh
```

The script builds `silmaril-parse`, links the plugin, and sets `silmaril.parserPath` in Binary Ninja's `settings.json` to the checkout executable. The setting preserves a checkout-local symlink when the executable comes from Nix. Setup backs up changed settings, runs the tests, and writes parse-tree sidecars for `sample.eml` and the pinned `hello-gcc` when present under `/tmp/silmaril-binja-demo/`. With the Python API available from the active interpreter or application bundle, setup also saves and checks a database for each fixture.

```sh
./tools/binja-silmaril/setup-macos.sh --open
./tools/binja-silmaril/setup-macos.sh --skip-build --install-python-api
./tools/binja-silmaril/setup-macos.sh --uninstall
```

Use `--app '/path/to/Binary Ninja.app'` or `BINARYNINJA_APP` to select an app, and `--bn-user-dir PATH` or `BN_USER_DIRECTORY` for a custom user directory. The default directory is `~/Library/Application Support/Binary Ninja`. `--force` moves an existing `silmaril` plugin directory to a timestamped backup outside `plugins`. `--uninstall` removes the symlink and exporter setting. If Binary Ninja was open during setup, restart it to pick up the plugin and setting.

### Open an ELF or Email file from the terminal

```sh
./tools/binja-silmaril/open-in-binja-macos.sh ./my.elf
./tools/binja-silmaril/open-in-binja-macos.sh tools/binja-silmaril/fixtures/sample.eml
./tools/binja-silmaril/open-in-binja-macos.sh ./my.elf --json ./analysis.json --out ./my.bndb
```

The helper generates `<file>.parse-tree.json` and opens the annotated `<file>.bndb` when the headless API loads. On a GUI-only install opening an `.eml` directly lets the EML view run the parser. When the helper produces a sidecar for a GUI-only install, it prints the path for **Plugins → Silmaril → Load Silmaril JSON Sidecar...**. Use `--json` to reuse an analysis and `--out` to choose an output stem. The default output directory is a fresh temporary directory.

## Binary Ninja compatibility

Tags, proof comments, reports and headless export use the public APIs available in Binary Ninja 4.1 stable (build 5747) and later. Render Layers are available in 5.x and 6.x. The plugin can decorate function lines and blocks in 5.x. In 6.x, Linear View also supplies the BinaryView directly on data lines, including Raw. The layer starts disabled. [Binary Ninja 4.1 API](https://github.com/Vector35/binaryninja-api/tree/v4.1.5747-stable/python) · [5.0 RenderLayer](https://github.com/Vector35/binaryninja-api/blob/v5.0.7648-stable/python/renderlayer.py) · [6.0 Linear View](https://github.com/Vector35/binaryninja-api/blob/stable/6.0.10601/python/lineardisassembly.py)

## Manual installation

Build the parser and link the plugin from the Silmaril checkout. The following commands use the Linux user directory.

```sh
lake build --wfail silmaril-parse
mkdir -p ~/.binaryninja/plugins
ln -s "$(pwd)/tools/binja-silmaril" ~/.binaryninja/plugins/silmaril
```

Restart Binary Ninja and use **Plugins → Silmaril → Run Silmaril Parser on Current File**. The command exports the current Raw bytes, including unsaved edits, to a temporary file and runs the parser in auto mode. Configure the parser executable in Binary Ninja Settings, or set `SILMARIL_PARSER`. Executable discovery also checks the checkout build and `PATH`. Older installations can use `silmaril.elfStagedPath` or `SILMARIL_ELF_STAGED` for the legacy ELF layout exporter.

```sh
.lake/build/bin/silmaril-parse --format auto --json examples/dyn/pinned/hello-gcc > hello-gcc.parse-tree.json
.lake/build/bin/silmaril-parse --format auto --json tools/binja-silmaril/fixtures/sample.eml > sample.eml.parse-tree.json
```

**Load Silmaril JSON Sidecar...** accepts `silmaril.parse-tree.v1`, `silmaril.elf-staged.layout.v1`, `silmaril.elf-pages.v1`, and `silmaril.region-partition.v0`. Loading checks the Raw file size and SHA-256 when the sidecar includes a digest. [ELF reader](../../docs/projects/elf-reader.md) · [Region-partition manifest](https://github.com/hiloopai/silmaril-lean/pull/7455)

## Explore the annotated file

- Switch between **ELF** or **EML** and **Raw** using Binary Ninja's view selector. ELF shows virtual addresses and the loader's Memory Map. EML provides a 1:1 readable byte segment, named header and MIME sections, typed data variables, and data symbols. EML checks for `message.eml.silmaril.json` or `message.silmaril.json` next to the input before running `silmaril-parse`. An unavailable parser or invalid sidecar leaves the original bytes readable. Raw shows all file offsets, including ELF ranges without a virtual address.
- Use the **Tags** sidebar to find range starts and symbol differences. Compare the orange **Silmaril Symbol Diff** tags with Binary Ninja's Symbols sidebar. The plugin compares defined, addressable symbol names and addresses and shows differences without changing Binary Ninja's symbol table.
- Enable **Silmaril** in the Linear or Graph view **Render Layers** menu. The layer shows coverage and the containing region on addressed lines. Theorem counts and axiom summaries appear at proof-window starts. Comments at those addresses include the Lean declaration, source line, statement and recorded kernel status.
- Use **Show Structure / Proof FlowGraph** to open **TBytes decomposition tree**, **Structure & file regions**, or **Parser process diagram & provenance**. The layout report lists bytes with no address in the current view. The process diagram shows ordered input and output ports, splits (⊗), copies (Δ), parser steps, and discards (⏚). Green edges carry decoded values and red edges lead to discard. ELF symbol resolution joins the symbol-table and linked string-table lanes. Theorem declarations have their own root. Large reports retain the header and linked symbol and string tables and summarize excess section lanes.
- **Clear Silmaril Annotations** removes the tags and proof comment blocks created by the plugin. It keeps other tags and user comment text, including edits made inside a generated block.

## Parse-tree contract

Both modes emit the same schema. Positive-width TBytes leaves generate contiguous tokens over the file, branches generate CST nodes, and adjacent tokens of the same coverage class form coverage runs. The producer checks that the tree serializes to the original bytes before emitting JSON. The sidecar includes the source SHA-256. Overlays describe named file spans that may overlap. Parser morphisms record successful decoder observations over those spans. The theorem records link these file windows to the Lean declarations for the retained tree, source framing, and bounded ELF regions.

The optional `process_diagram` field lists the category, boundary wires, and boxes with ordered input and output wire IDs. Each wire has one producer and at most one consumer. Split outputs partition their input span, including MIME framing bytes. Wire spans refer to the original source, including for decoded values. Retention annotations describe each observation and the effects shown on its lanes. The Mathlib parser categories use product inputs and outputs, and graded tensor products meet the component grades. Discard to the bottom grade is available for graded observations. On older sidecars, the plugin estimates the process topology from the recorded morphism names and enclosing spans.

In the parser categories, copy is natural because a successful transport yields one value. Discard is natural exactly when transport is total. Restricting to total transports gives the Cartesian product projections and pairing, with the unit as the terminal object.

ELF uses the staged ELF64 little-endian reader. Structural tables take precedence over overlapping section payloads. The primary tree accounts for padding and unclaimed bytes. Segments, sections, and successfully read symbols remain available as overlays.

Email uses RFC 5322 CRLF framing and MIME boundary and transfer readers. Folded and UTF-8 field values retain their original octets. Multipart bodies and embedded identity-encoded messages share a depth limit of 64. Valid base64 or quoted-printable spans report the decoded byte count as a graded parser observation, and the primary partition keeps the encoded octets. The header summary records when the strict plain decoder succeeds. LF-only mail can be opened in the EML view with byte access, and the parser reports a framing rejection.

## Save a headless database

Use a local Python interpreter configured for your licensed Binary Ninja Commercial Python API.

```sh
python3 tools/binja-silmaril/annotate_bndb.py examples/dyn/pinned/hello-gcc \
  --parser .lake/build/bin/silmaril-parse --out hello-gcc.bndb

python3 tools/binja-silmaril/annotate_bndb.py tools/binja-silmaril/fixtures/sample.eml \
  --parser .lake/build/bin/silmaril-parse --out sample.eml.bndb
```

The script saves ELF or EML analysis in a new `.bndb`. Install the plugin in the GUI to reopen the EML view and access the RenderLayer and FlowGraph commands.

## Test without Binary Ninja

```sh
python3 -m unittest discover -s tests/tools/binja-silmaril -v
```

The tests use an in-memory Binary Ninja API double. When `.lake/build/bin/silmaril-parse` exists, they exercise the native parser on a pinned ELF and five CRLF emails through the API double, including typed EML variables, annotations, all three FlowGraphs, and the headless database entry point. Building `elf-staged` also enables the original layout regression.

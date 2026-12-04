# Silmaril for Binary Ninja Commercial

Stage 1 loads Silmaril JSON into Binary Ninja 6.0 (build 10601) or later. The plugin uses Python's standard library and the Binary Ninja API. The Lean executable runs as a separate process.

## Install and run

Build the exporter and link the plugin from the Silmaril checkout.

```sh
lake build --wfail elf-staged
mkdir -p ~/.binaryninja/plugins
ln -s "$(pwd)/tools/binja-silmaril" ~/.binaryninja/plugins/silmaril
```

Restart Binary Ninja. Open an ELF64 little-endian binary, then use **Plugins → Silmaril → Run elf-staged on Current File**. The command reads the current Raw bytes, including unsaved edits, and runs the exporter on a temporary copy. Configure **Silmaril → elf-staged executable** in Binary Ninja Settings with an absolute path if needed. The plugin then checks, in order, the setting, `SILMARIL_ELF_STAGED`, `.lake/build/bin/elf-staged` under the plugin, input and working directories or their ancestors, and `PATH`.

You can also export the layout and load it as a sidecar.

```sh
.lake/build/bin/elf-staged layout --json examples/dyn/pinned/hello-gcc > hello-gcc.layout.json
```

Choose **Load Silmaril JSON Sidecar...** for that file, the `elf/f/SLUG.json` output from `elf-pages OUTDIR`, or a `silmaril.region-partition.v0` JSON manifest. Sidecars must match the Raw file size and, when supplied, SHA-256. The native layout format supplies the size. The `elf-pages` and region-partition formats also supply a hash. [ELF reader](../../docs/projects/elf-reader.md) · [Region-partition manifest](https://github.com/hiloopai/silmaril-lean/pull/7455)

## Explore the annotated file

- Switch between **ELF** and **Raw** using Binary Ninja's view selector. ELF shows virtual addresses and the loader's Memory Map. Raw shows file offsets in Hex and Linear views, including unmapped symbol tables, section names, and gaps. The plugin annotates both the active ELF and its underlying Raw view in a single operation.
- Use the **Tags** sidebar to find range starts and symbol differences. Compare the orange **Silmaril Symbol Diff** tags with Binary Ninja's Symbols sidebar. The plugin compares defined, addressable symbol names and addresses and shows differences without changing Binary Ninja's symbol table.
- Enable **Silmaril** in the Linear or Graph view **Render Layers** menu. The layer shows coverage and the containing region on addressed lines. Theorem counts and axiom summaries appear at proof-window starts. Comments at those addresses include the Lean declaration, source line, statement and recorded kernel status.
- Use **Show Structure / Proof FlowGraph** to open a layout report, the CST tree when available, or theorem provenance grouped by claim. The layout report lists bytes with no address in the current view. Large reports show up to 800 region, CST or theorem detail nodes and count omitted rows. The loaded sidecar and annotations retain the full data.
- **Clear Silmaril Annotations** removes the tags and proof comment blocks created by the plugin. It keeps other tags and user comment text, including edits made inside a generated block.

The native layout classifies layout reads, remaining section payload, all-zero gaps, and gaps containing at least one nonzero byte. Intervals are half-open file ranges. Overlapping layout reads take precedence over section payload, and regions are bounded by the input size. Symbol table parse failures are recorded in `unparsed_symbol_tables` by section index. Only `elf-pages` supplies recorded Lean theorem provenance. Loading a sidecar displays its claims.

## Save a headless database

Use a local Python interpreter configured for your licensed Binary Ninja Commercial Python API.

```sh
python3 tools/binja-silmaril/annotate_bndb.py examples/dyn/pinned/hello-gcc \
  --elf-staged .lake/build/bin/elf-staged --out hello-gcc.bndb

python3 tools/binja-silmaril/annotate_bndb.py examples/dyn/pinned/hello-gcc \
  --json hello-gcc.layout.json --out hello-gcc-sidecar.bndb
```

The script saves the annotated analysis in a new `.bndb`. Install the plugin in the GUI to access the RenderLayer and FlowGraph commands when you reopen it.

## Test without Binary Ninja

```sh
python3 -m unittest discover -s tests/tools/binja-silmaril -v
```

The tests use an in-memory Binary Ninja API double. When `.lake/build/bin/elf-staged` exists, they also run the native exporter on the pinned ELF and feed the resulting JSON into annotations, the render layer and a layout graph.

# SQLite source-tree HDD prototype

`generate.py` reads an extracted SQLite 3.54.1 Fossil snapshot. It parses the
`F` records in `manifest`, streams bounded file reads, verifies the recorded
SHA-1 or SHA3-256 digest, and emits one named HDD `File` value per selected
tracked path plus one deterministic `Root` value. No archive or generated full
tree is checked into the repository.

The default selection is the complete tracked set. Use `--path` or `--prefix`
for a small source subtree. `census` prints the tracked statistics. `verify`
checks every F-record digest. `generate --dry-run` performs the full census and
selection without writing Lean. Generation output is written atomically to a
new directory.

```sh
python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py census SOURCE
python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py verify SOURCE
python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py generate SOURCE OUT \
  --page-size 512 --prefix src
python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py generate SOURCE OUT \
  --dry-run
```

The committed Stage 1 fixture uses the paths in `stage1.paths`. Its compact
manifest and measured command results are `stage1-manifest.json` and
`stage1-measurements.json`.

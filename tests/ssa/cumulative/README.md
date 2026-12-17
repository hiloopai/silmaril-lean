# Compare Neel Krishnaswami’s SSA-v2 declarations

The compiler of each checkout reads its own object files. The interchange
file contains expression nodes, source positions and declaration kinds.
Keep it in a temporary directory. You need a clean checkout of
[Krishnaswami’s development](../../../NOTICES/KrishnaswamiSSA/README.md)
at one of the two commits below. Set `SSA_V2` to its absolute path.
Run both blocks from the Silmaril root in the same Bash session with
both toolchains available through elan. Each source pin has a separate
inventory. Both use the same Silmaril import and name map.

## Export under the source toolchain

```sh
set -eu
t="$PWD/tests/ssa/cumulative"
out=$(mktemp -d)
pin=$(git -C "$SSA_V2" rev-parse HEAD)
case "$pin" in
  2cf150eaba886f3be0bd3ebb420418dd3dac3aef) suffix='' ;;
  1d6c8bd434038c55485d537832a945dc6a7d673c) suffix=-1d6c8bd4 ;;
  *) echo "Unknown source pin" >&2; exit 1 ;;
esac
(
  cd "$SSA_V2/lean"
  test -z "$(git status --porcelain -- .)"
  lake build SSA
  lake env lean --run "$t/Closure.lean" "source$suffix"
  lake env lean -R "$t" -c "$out/export.c" "$t/Declarations.lean"
  lake env leanc -O2 -o "$out/export" "$out/export.c"
  lake env "$out/export" export > "$out/source.jsonl"
  lake env "$out/export" export-rules > "$out/rules.jsonl"
  lake env "$out/export" dependencies > "$out/deps.tsv"
)
```

## Compare under the Silmaril toolchain

```sh
m=Silmaril.SSA.Krishnaswami2cf150ea.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false -c "$out/check.c" "$t/Declarations.lean"
lake env leanc -O2 -o "$out/check" "$out/check.c"
lake env "$out/check" "verify$suffix" "$out/source.jsonl" "$t/names.tsv" "$m" > "$out/results.tsv"
lake env "$out/check" verify-rules "$out/rules.jsonl" "$t/names.tsv" "$m" > "$out/rules.tsv"
python3 "$t/check.py" --pin "${pin:0:8}" "$out/results.tsv" "$out/deps.tsv" "$out/rules.tsv"
```

All three checks must pass. `verify` requires a distinct public kernel
name and a matching type for each source name. For definitions
it also compares values. `check.py` checks fingerprints of the
source locations and dependencies, including generated helpers.
It rejects missing rows, reused names and mismatches. `verify-rules`
separately checks `CDerOn`, `CStep` and the 112 constructors of each.
The source compiler gives these generated declarations no range.
Their line number in the separate report is zero.

For diagnostics at `2cf150ea`, use `report` instead of `verify` to write the same
table without requiring every comparison to succeed. The columns
give the source module, line, source name, Silmaril module, kernel
name, type result and definition value result. Theorem bodies are
outside this comparison. `same` ignores local names and metadata.
`defeq` uses the Lean kernel after checking the translated expression.
`different` means the comparison failed. `untyped` means the
translated expression did not typecheck. Neither failure proves
that no adapter exists.

The export expands source-generated helpers in definition bodies.
It includes constructor lists, indices, parameter counts and field
counts. The comparison checks exported names, kinds, universe
arities and the implicit or explicit status of outer arguments.
For `parser`, it checks and renames the quoted syntax tag of
`lg_simp` before comparing the rest of its descriptor. For the two
model records it checks the grouped fields and constructors, then
uses the existing flat presentations in applications. The source
dependency graph follows types, constructor lists and definition
values. The separate axiom audit follows proofs as well.

## Check a new adapter

Copy [names.tsv](names.tsv) outside the checkout. Each row is a source
and a kernel name, separated by a tab. The longest prefix ending at a
name component wins. Unmatched names keep their spelling. To change one
entry, replace its row or insert a more specific name. Avoid duplicate
keys. Substituting a family prefix also affects its constructors and
projections unless they already have more specific rows.

Build the additional public headers. Pass the new map and append the
extra module names after `"$m"` on the `verify` command line. A
declaration with the right type can still depend on a changed
inductive or definition. For instance, recheck `CCtxDer`,
`GenReg`, `GenLab`, `CJudg.Gen` and `CJudg.Follows` together.

# Compare Neel Krishnaswami’s SSA-v2 declarations

The compiler of each checkout reads its own object files. The interchange
file contains expression nodes, source positions and declaration kinds.
Keep it in a temporary directory. You need a clean checkout of
[Krishnaswami’s development](../../../NOTICES/KrishnaswamiSSA/README.md)
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. Set `SSA_V2` to its
absolute path. Run from the Silmaril root in Bash with both toolchains
available through elan.

## Export under the source toolchain

```sh
set -eu
t="$PWD/tests/ssa/cumulative"
out=$(mktemp -d)
(
  cd "$SSA_V2/lean"
  test "$(git rev-parse HEAD)" = 2cf150eaba886f3be0bd3ebb420418dd3dac3aef
  test -z "$(git status --porcelain -- .)"
  lake build SSA
  lake env lean --run "$t/Closure.lean" source
  lake env lean -R "$t" -c "$out/export.c" "$t/Declarations.lean"
  lake env leanc -O2 -o "$out/export" "$out/export.c"
  lake env "$out/export" export > "$out/source.jsonl"
  lake env "$out/export" dependencies > "$out/deps.tsv"
)
```

## Compare under the Silmaril toolchain

```sh
m=Silmaril.SSA.Krishnaswami2cf150ea.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false -c "$out/check.c" "$t/Declarations.lean"
lake env leanc -O2 -o "$out/check" "$out/check.c"
lake env "$out/check" report "$out/source.jsonl" "$t/names.tsv" "$m" > "$out/results.tsv"
python3 "$t/check.py" "$out/results.tsv" "$out/deps.tsv"
```

`check.py` compares the result with the published exceptions,
detecting added **and removed** entries. It checks fingerprints of
the source locations and the dependency lists of all 36,703
declaration occurrences. Both comparison modes reject a translation
that maps two distinct names to one target. For strict
comparison use `verify` in place of `report`. It exits with failure
while any type or definition value mismatch remains. The columns
give the source module, line, source name, Silmaril module, kernel
name, type result and definition value result. Theorem bodies are outside
this comparison. `same` ignores local names and metadata. `defeq` uses
the Lean kernel after checking the translated expression. `different`
means the comparison failed. `untyped` means the translated expression
did not typecheck. Neither failure proves that no adapter exists.

The export expands source-generated helpers in definition bodies.
It includes constructor lists, indices, parameter counts and field
counts. The comparison checks exported names, kinds, universe arities
and the implicit or explicit status of outer arguments. See the
[definition comparisons](../../../docs/ssa/ssa-v2/2cf150ea-values.tsv).
For `parser`, the checker verifies and renames the syntax node tag of
`lg_simp` before comparing the rest of its descriptor. For the two
model records it checks the grouped fields and constructors, then uses
the existing flat presentations in applications. The transitive
dependency check follows types, constructor lists and definition values
in the source, including generated helpers on those paths.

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
inductive or definition. Consult the [direct type comparisons](../../../docs/ssa/ssa-v2/2cf150ea-gaps.tsv)
and [dependent declarations](../../../docs/ssa/ssa-v2/2cf150ea-dependent.tsv).
In particular, recheck `CCtxDer`, `GenReg`, `GenLab`, `CJudg.Gen`
and `CJudg.Follows` together.

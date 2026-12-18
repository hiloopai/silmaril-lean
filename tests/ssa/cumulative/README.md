# Compare Neel Krishnaswami’s SSA-v2 declarations

## Split edition

The [edition through `f590ad4c`](../../../docs/ssa/ssa-v2/krishnaswami-f590ad4c.md)
adds eleven whole-source comparisons after `4e6bef02`. From the
Silmaril root with the pinned dependencies installed, run

```bash
bash tests/ssa/cumulative/check-split.sh
```

This runs scoped `make check`, checks the guide and its links, rechecks
the historical and new closure inventories, and compares exports and
owners in both orders. It compiles 42 clients and fixtures separately
and again with their author imports replaced by the current collection
or the reversed family imports followed by the pinned root. It audits
their axioms and runs the split proof and [operator controls](../split-transitions/Pair.lean).
It ends with fresh kernel replay of the preceding, pinned and current
imports. No source repository is required.
Set `JOBS` to run independent checks concurrently if memory permits.

### Compare the original Lean builds

Set `SSA_V2` to a local Git store with the [pinned history](split-pins.tsv).
The three columns are the commit and the `lean/` and `notes/` tree IDs.
Only Git metadata and Lean inputs are read. [history.py](history.py)
checks the uninterrupted parent chain and prints the first commit for
each of the 12 Lean trees, including the preceding edition.
`b8884ccb` changes only the notes.

```bash
t=tests/ssa/cumulative
python3 -B "$t/history.py" "$SSA_V2"
```

Set `BUILDS` to a directory of prepared projects, one per printed
commit, at `$BUILDS/<first-eight-digits>/lean`. Use Lean **4.34.0**
and the exact package revisions in each original manifest, including
Mathlib `5ed2965256430c3649e86755f9576b54eca72435`.
The checker verifies the Lean input blobs and compiler and runs
`lake build SSA` in each project. Install the pinned packages first.
The original source emits warnings. The Silmaril build and all
comparison drivers treat warnings as errors.

Each project can be a sparse Git worktree restricted to `lean/`.
The check runs offline. For the final pin, keep the Git blobs for
the Lean files at `3d458426` locally too. The split check reads
those earlier inputs even in single-pin mode.

After the public checks, run

```bash
python3 -u -B "$t/split_edition.py" --source "$SSA_V2" --builds "$BUILDS"
```

For a separate fresh kernel replay of each original import, run

```bash
set -euo pipefail
pins=$(python3 -B "$t/history.py" "$SSA_V2")
while read -r commit; do
  (cd "$BUILDS/${commit:0:8}/lean" && lake env leanchecker --fresh SSA)
done <<< "$pins"
```

Alternatively run one revision at a time. With a checkout at
`f590ad4c` and the project in `$SSA_V2/lean`, for example, use

```bash
python3 -u -B "$t/split_edition.py" --source "$SSA_V2" --pin f590ad4c
```

The full run checks the [inventories](split-inventories.tsv) and the
source axiom closure at each pin. The first row also uses the frozen
`4e6bef02` import and fingerprints. Each successive map comes from
the [released per-command layers](../split-transitions/inventory.py).
The final layer retains older owners for methods outside the split.
`locations`, `dependencies` and `generated` use the sorted
fingerprints in [check.py](check.py). `dag` and `report` hash the raw
export and the strict, ordered comparison including public names and
declaring modules. The two orders must produce the same report.
For the cross-edition totals in the guide, take the union of column
3 (source) or 5 (target) of the 12 reports where column 2 is nonzero.

The [split driver](split_edition.py) specializes the cumulative
exporter and checker in a temporary directory using the
[shipped typed operator checks](../split-transitions/operators.py).
It strips all six blanket set aliases from each map. It also reruns
the [two-way comparison](../split-transitions/compare.py) of the
affected split records and regenerates the split from pinned Lean
inputs. Only the older commands below use the original alias maps.

## Frozen editions through 4e6bef02

The compiler of each checkout reads its own object files. The interchange
file contains expression nodes, source positions and declaration kinds.
Keep it in a temporary directory. You need a clean checkout of
[Krishnaswami’s development](../../../NOTICES/KrishnaswamiSSA/README.md)
at one of the commits below. Set `SSA_V2` to its absolute path.
Run both blocks from the Silmaril root in the same Bash session with
both toolchains available through elan. Each source pin has a separate
inventory. The [historical import](../../../docs/ssa/ssa-v2/krishnaswami-2cf150ea.md)
covers two pins. The [later import](../../../docs/ssa/ssa-v2/krishnaswami-1eb1e67f.md)
covers five. They include both revisions of the closed results
after the change to effect transfer and the source immediately
before F0.
The [observer editions](../../../docs/ssa/ssa-v2/krishnaswami-4648594c.md)
add six checks. The [guarded backward simulation](../../../docs/ssa/ssa-v2/krishnaswami-2e3b0cdc.md)
and the [liberal merge](../../../docs/ssa/ssa-v2/krishnaswami-6807f849.md)
add two each. The [simulation with counted steps](../../../docs/ssa/ssa-v2/krishnaswami-710257e1.md)
adds one. The [forward simulation and guarded merge](../../../docs/ssa/ssa-v2/krishnaswami-eacde6ef.md)
and [the correction to partial equivariance](../../../docs/ssa/ssa-v2/krishnaswami-pe-known.md)
add [six inventories](merge-pins.tsv). The
[probe-chain and continuation proofs](../../../docs/ssa/ssa-v2/krishnaswami-4e6bef02.md)
add [eight](probe-pins.tsv). These observer editions
use the same 113 rules. The instructions select
the permanent import for each pin.

## Export under the source toolchain

```bash
set -euo pipefail
t="$PWD/tests/ssa/cumulative"
out=$(mktemp -d)
pin=$(git -C "$SSA_V2" rev-parse HEAD)
if [[ $pin == 855e16a92b3a718e5f7d7d28972118c2f2ec1ad8 ]]; then
  # The note corrections use the Lean inventory at 48b69ab8.
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = b5b6c2dc354af79eeb77af39dae18db9411387ba
  pin=48b69ab84aa82be441c36f6c24e1a5456d05460a
fi
if [[ $pin == 1e82f20eee2c7bb50d592d0b1e80aaf1c300166f ||
      $pin == 5ec76cfadc4ce16a70a93eed060b7fa315f6ca82 ||
      $pin == 306d386898fa159505c5824572a3a00526983201 ||
      $pin == acc83fbe422fbbfd473dd95b4902e70a8811e6bc ||
      $pin == f132d9964aedffa4aaa24c52ba6481db0aa8eb6c ]]; then
  # These readings change only the notes.
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = 6646d114e24ca4311aee6875a9055a9098d978c1
  pin=4648594c6300d96144a76f874f32d20dd76526cc
fi
if [[ $pin == d5d5053948554e13780d6ae8d66fa78a3541084c ]]; then
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = 16bcc78df1c1c8db46870c7ee35ed24cec79bc2c
  pin=292a06459da26711d8b4d83684745d756f962404
fi
if [[ $pin == 54b3d6da90622447473cb71fcfa7f5d12228bdbe ]]; then
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = 7681fcc182d07692922ebe686baf3d751b4e9679
  pin=2e3b0cdc4620ec7283cf76181cbfd911a16b7d46
fi
if [[ $pin == e9f37eae572584fa587243dfea3b5192ba96bc38 ||
      $pin == c535101a9dbb01eb31364930b8591d882c9ca505 ]]; then
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = 029fe992b19c1f5f678beed79c0abe1c1fceb6ba
  pin=dd41cec8a03d018d53a21f7d05d5f870e5e3cc3f
fi
if [[ $pin == 3fc5e819e975821765b4ec38edd5080544be26c5 ]]; then
  test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = 2fe5f8be5b31dcacd208bdd817e1ae7f3e3e598e
  pin=6807f84994b3fcea242231f64cc8f6ebc6d1246e
fi
# For the forward and merge editions, select the first commit
# with this Lean tree. Intervening notes edits use the same code.
tree=
while read -r commit lean_tree notes_tree; do
  if [[ $lean_tree != "$tree" ]]; then tree=$lean_tree; first=$commit; fi
  if [[ $pin == "$commit" ]]; then
    test "$(git -C "$SSA_V2" rev-parse HEAD:lean)" = "$tree"
    pin=$first
    break
  fi
done < <(cat "$t/merge-pins.tsv" "$t/probe-pins.tsv")
suffix=-${pin:0:8}
exporter=export
m=Silmaril.SSA.Krishnaswami2cf150ea.Thms
audit=joint
maps=("$t/names.tsv")
case "$pin" in
  2cf150eaba886f3be0bd3ebb420418dd3dac3aef) suffix='' ;;
  1d6c8bd434038c55485d537832a945dc6a7d673c) ;;
  a743ddf418004dd17b504a146be59e99a84b64d5|\
  48b69ab84aa82be441c36f6c24e1a5456d05460a)
    m=Silmaril.SSA.Krishnaswami1eb1e67f.Thms
    audit=joint-1eb1e67f
    maps+=("$t/f103e7f4.tsv" "$t/eq-effect.tsv") ;;
  f103e7f4d8610c940e6caaf04c34d377ca9d05e1|\
  dc3d317947fdbd82d63c40be66322a379f4c297c|\
  1eb1e67f1527e94652b69e5cc936b85c4a3e0011)
    m=Silmaril.SSA.Krishnaswami1eb1e67f.Thms
    audit=joint-1eb1e67f
    maps+=("$t/f103e7f4.tsv")
    if [[ $suffix != -f103e7f4 ]]; then
      maps+=("$t/1eb1e67f.tsv")
      exporter=export-113
    fi ;;
  93091d3d380baefbd3b15e7991c3e9470559925d|\
  c89fc0e23c4af994033f7f6d3bb2d546cc6bde33|\
  75aa59107120adcbee0f0e0c519e08f731ad7f66|\
  2a3fbcd13e38ad185ed8acbcb285670799c42afa|\
  35c1ddb8d54016a819c931eaf954b576c48e3f1d|\
  4648594c6300d96144a76f874f32d20dd76526cc|\
  292a06459da26711d8b4d83684745d756f962404|\
  2e3b0cdc4620ec7283cf76181cbfd911a16b7d46|\
  dd41cec8a03d018d53a21f7d05d5f870e5e3cc3f|\
  6807f84994b3fcea242231f64cc8f6ebc6d1246e|\
  710257e12e8dac0ef061768bb347ce4983dafd56|\
  9a240ab84a27c688ac6b175dea8a19424b47008c|\
  c5ae4fbfbd6231c7344ca4425afb6bc6860a9445|\
  5da8f37b4476efb6f8698b5d7f752c82c8b15273|\
  c314fd3e43d75001809225c02af0b151f555c373|\
  e4af7af9c2c80e8a1127c424e6398732ed3f78bd|\
  eacde6ef2bf24484bb990e54ee63f9546111c73c|\
  79f482db6a92dbb0509b36a24a5344ffa65aabf9|\
  85664de666a61232c550a7f2165b318791325720|\
  12a1dcfa25edb35efda91b7370db4d45d2fa11b1|\
  e0e5f17e43374716da33145316c1971267c7fd24|\
  c44d1a9d3a0624998e63e1219a4112ad1ee31bd5|\
  2d0080c609ab86c94ceec0991a2a93b69b488fdf|\
  77bedd6d476ff1e4d0703cf224f424498ba00d88|\
  4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8)
    exporter=export-113
    maps+=("$t/f103e7f4.tsv" "$t/1eb1e67f.tsv")
    for edition in 93091d3d c89fc0e2 75aa5910 2a3fbcd1 35c1ddb8 4648594c \
                   292a0645 2e3b0cdc dd41cec8 6807f849 710257e1 \
                   9a240ab8 c5ae4fbf 5da8f37b c314fd3e e4af7af9 eacde6ef \
                   79f482db 85664de6 12a1dcfa e0e5f17e c44d1a9d 2d0080c6 77bedd6d 4e6bef02; do
      maps+=("$t/$edition.tsv")
      if [[ $suffix == "-$edition" ]]; then break; fi
    done
    case "$edition" in
      93091d3d|292a0645|2e3b0cdc|710257e1) root=$edition ;;
      9a240ab8|c5ae4fbf|5da8f37b|c314fd3e) root=c314fd3e ;;
      e4af7af9|eacde6ef) root=$edition ;;
      79f482db|85664de6|12a1dcfa|e0e5f17e|c44d1a9d|2d0080c6|77bedd6d|4e6bef02) root=4e6bef02 ;;
      dd41cec8|6807f849) root=6807f849 ;;
      c89fc0e2|75aa5910|2a3fbcd1) root=2a3fbcd1 ;;
      35c1ddb8|4648594c) root=4648594c ;;
    esac
    m="Silmaril.SSA.Krishnaswami${root^}.Thms"
    audit="joint-$root" ;;
  *) echo "Unknown source pin" >&2; exit 1 ;;
esac
(
  cd "$SSA_V2/lean"
  test -z "$(git status --porcelain -- .)"
  lake build SSA
  lake env lean --run "$t/Closure.lean" "source$suffix"
  lake env lean -DwarningAsError=true -DautoImplicit=false -R "$t" -c "$out/export.c" "$t/Declarations.lean"
  lake env leanc -O2 -o "$out/export" "$out/export.c"
  lake env "$out/export" "$exporter" > "$out/source.jsonl"
  lake env "$out/export" dependencies > "$out/deps.tsv"
)
```

## Compare under the Silmaril toolchain

```bash
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false --run "$t/Closure.lean" "$audit"
lake env lean -DwarningAsError=true -DautoImplicit=false -c "$out/check.c" "$t/Declarations.lean"
lake env leanc -O2 -o "$out/check" "$out/check.c"
lake env python3 "$t/regression.py" "$out/check"
lake env "$out/check" "verify$suffix" "$out/source.jsonl" "${maps[@]}" "$m" > "$out/results.tsv"
python3 "$t/check.py" --pin "${pin:0:8}" "$out/results.tsv" "$out/deps.tsv"
lake env leanchecker --fresh "$m"
```

All commands must pass. [Closure.lean](Closure.lean) requires the
[79 historical families](families.txt) and checks all 2,924 of their
theorem headers. For the later import it also requires the
[additional families](families-1eb1e67f.txt). Each observer
edition adds its own list of families
([93091d3d](families-93091d3d.txt),
[2a3fbcd1](families-2a3fbcd1.txt),
[4648594c](families-4648594c.txt),
[292a0645](families-292a0645.txt),
[2e3b0cdc](families-2e3b0cdc.txt),
[6807f849](families-6807f849.txt),
[710257e1](families-710257e1.txt),
[c314fd3e](families-c314fd3e.txt),
[e4af7af9](families-e4af7af9.txt),
[eacde6ef](families-eacde6ef.txt),
[4e6bef02](families-4e6bef02.txt)). Every theorem header in
these directories must be publicly imported. It checks the
module and declaration counts and follows private proof dependencies
for the axiom audit. [Declarations.lean](Declarations.lean) compares the following
declarations in a single pass. Distinct source names must map to
distinct kernel names.

1. Non-internal names with compiler ranges in SSA modules. Repeated
   names are checked at each source location.
2. `CDerOn`, `CStep` and their constructors. Each has 112 through
   `f103e7f4` and 113 from `dc3d3179` onwards.
3. Every other SSA constant still referenced by the exported types
   and definition values, recursively. This includes projection
   parents, constructors and the right-hand sides of recursor rules.
   Missing names and unsupported declaration kinds fail the check.

The second and third groups have line number zero.
All targets must be public except four generated equation lemmas in
the last group. `Alg.presAct.eq_1` and `Tm.up.eq_1`, `.eq_7` and
`.eq_8` live with the Silmaril proofs. The check compares their
types in the private environment.
[check.py](check.py) fingerprints the locations, the unexpanded
source dependency graph and the additional helper inventory. It checks
the generated tables against the source rule enumeration. Fingerprints
check completeness. The Lean comparison checks the target expressions.

### Negative controls

The [regressions](regression.py) also run with just Silmaril installed.
Set `t="$PWD/tests/ssa/cumulative"` and `out=$(mktemp -d)`, then run
the three commands above that compile `check.c`, link `check` and run
`regression.py`. An unchanged fixture must pass. Each of five variants
must fail at precisely the changed row. They change a constructor field,
an implicit argument, a private bound used in a proposition, a match
pattern (`some 0` to `some 1`), and a definition reached through a
second generated definition. Neither of the latter two definitions
has a source range.

The fixture also exercises the lookup of layered names. It checks a
new family prefix, an exception for one constructor, an unrelated
entry in the original map and rejection of a duplicate key.

### Reading the results

For diagnostics at `2cf150ea`, use `report` instead of `verify` to write the same
table without requiring every comparison to succeed. The columns
give the source module, line, source name, Silmaril module, kernel
name, type result and definition value result. Theorem bodies are
outside this comparison. `same` ignores local names and metadata.
`defeq` uses the Lean kernel after checking the translated expression.
`different` means the comparison failed. `untyped` means the
translated expression did not typecheck. Neither failure proves
that no adapter exists.

Before encoding types and values, the exporter recursively substitutes
the bodies of internal SSA constants and matchers where available.
Thus a reused matcher name cannot hide a change in the cases of a
proposition. The comparison checks kinds, universe arities, the
implicit or explicit status of outer arguments, constructor order,
indices, parameter counts and field counts. `recursor` indicates
matching parent lists, parameters, indices, motives, minor premises,
K reduction flag and ordered constructor rules including field counts
and right-hand sides.
For `parser`, it checks and renames the quoted syntax tag of
`lg_simp` before comparing the rest of its descriptor. From
`a743ddf4`, the `derive_rule_set` descriptor maps to
[`SSA.Va743ddf4.Ref.ruleSetSyntax`](../../../Silmaril/SSA/KrishnaswamiEqEffect/Generic/Calculus/Conc/MetaRules/Defs.lean).
The check compares the original optional `with` clause as data.
Silmaril registers the two command forms separately. For the two
model records it checks the grouped fields and constructors, then
uses the existing flat presentations in applications.

### Limits

The check compares expressions in Silmaril's kernel after translation.
It trusts the two pinned compilers and their external libraries. For
intersection and union it uses `Min.min` and `Max.max` and the
corresponding `Set` and `Finset` instances. The function-space
instance becomes `Pi.instOmegaCompletePartialOrder`. These seven
external aliases and all unchanged external constants are outside the
recursive SSA comparison.

There is no requirement for identical proofs, local binder names,
attributes, elaboration, macro expansion, native code or unrelated
generated and private names. Internal proof terms embedded in exported
values may be unfolded. The comparison uses Lean proof irrelevance.
The axiom audit and fresh kernel replay are separate proof checks.

## Check a new adapter

Each row in `maps` gives a source and a target, separated by a tab.
**Look in the last file first.** Within a file the longest matching
prefix ending at a name component wins. Append the unmatched suffix
to the target. If no file mentions the name or a prefix, the name
keeps its spelling.
Duplicate keys in one file are errors. A new family prefix affects
even a constructor or projection with its own entry in an older map.
The two grouped model records receive the extra translation above.

The two effect-transfer revisions share [the 112-rule map](f103e7f4.tsv).
[Seven entries](eq-effect.tsv) select earlier soundness and determinacy
theorems and the two names ending in `_noRo`. The source inventories
have the same size but different fingerprints. They check the
`_noRo` signatures at `a743ddf4` and the `_noUnif` signatures at
`48b69ab8`, all in `SSA.Va743ddf4`. The manuscript revision
`855e16a9` has the same Lean tree as `48b69ab8`.

Copy the last map outside the checkout, edit the copy and use it in
place of the original. Build the additional public headers and append
their module names after `"$m"` on the comparison command line. A
declaration with the right type can still depend on a changed
inductive or definition. For instance, recheck `CCtxDer`,
`GenReg`, `GenLab`, `CJudg.Gen` and `CJudg.Follows` together.

### Which statements depend on a changed context rule?

After the two blocks above, run

```bash
for name in SSA.Ref.CCtxDer SSA.SC.CtxEqAt; do
  python3 "$t/check.py" --pin "${pin:0:8}" --trace "$name" \
    "$out/results.tsv" "$out/deps.tsv" > "$out/${name##*.}.tsv"
done
```

Each table includes the named declaration, its direct and indirect
users, their public targets and one shortest path back to the name.
The paths follow the source graph of types, inductive constructors
and definition values. They can cross declarations without ranges.
The graph omits theorem proofs. The command checks the **whole**
report before printing any rows, including the standard and RA
declarations outside the paths.

For example, `SSA.Ref.CDerOn.ctxEqAt_thr` uses `SSA.SC.CtxEqAt`,
whose body quantifies over `SSA.Ref.CCtxDer`. Inspect the predicate’s
**value** as well as its type. In the
[earlier interface](../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/EraseLayers/Defs.lean),
`SSA.V2cf150ea.SC.CtxEqAt.ofPrevious` transports equality from
the preceding calculus. The equivalence `iff_previous` assumes
`¬ R false .roInv`. Neither adapter replaces the comparison of
the predicate and its users under the chosen rule table.

To test this distinction on **`2cf150ea`**, change just the
predicate’s target. Give its children explicit entries so that
they keep their targets. Run this after the trace above.

```bash
test "${pin:0:8}" = 2cf150ea
awk -F '\t' '$1 != "SSA.SC.CtxEqAt"' "$t/names.tsv" > "$out/older.tsv"
printf 'SSA.SC.CtxEqAt\tSSA.Vff77e904.SC.CtxEqAt\n' >> "$out/older.tsv"
awk -F '\t' '$3 ~ /^SSA[.]SC[.]CtxEqAt[.]/ {print $3 "\t" $5}' \
  "$out/CtxEqAt.tsv" >> "$out/older.tsv"
if lake env "$out/check" verify "$out/source.jsonl" "$out/older.tsv" "$m" \
    > "$out/older-results.tsv" 2> "$out/error"; then exit 1; fi
grep -F '9 mismatches among 20919 occurrences' "$out/error"
diff <(tail -n +2 "$out/CtxEqAt.tsv" | cut -f3 | sort) \
     <(awk -F '\t' '$6 == "different" || $7 == "different" {print $3}' \
         "$out/older-results.tsv" | sort)
```

The predicate still has the same type. Its body and the types of
all eight users fail the comparison.

### Does the older rest observer satisfy the new interface?

After the comparison for `292a0645`, redirect just `Env.rest`
to its earlier definition. Its type is unchanged. Its value and
five other checks must fail.

```bash
test "${pin:0:8}" = 292a0645
awk -F '\t' '$1 == "SSA.SC.Pool.Env.rest" {sub("V292a0645", "V2a3fbcd1")} {print}' \
  "$t/292a0645.tsv" > "$out/old-rest.tsv"
if lake env "$out/check" verify-292a0645 "$out/source.jsonl" \
    "${maps[@]:0:9}" "$out/old-rest.tsv" "$m" > "$out/rest.tsv" 2> "$out/error"; then exit 1; fi
grep -F '6 mismatches among 21556 occurrences of 21548 names in 953 modules' "$out/error"
awk -F '\t' '$3 == "SSA.SC.Pool.Env.rest" && $6 == "same" && $7 == "different" {ok=1}
  END {exit !ok}' "$out/rest.tsv"
```

### Can the later invariant replace the earlier one?

At `dd41cec8` select the three corresponding theorems that take
the 47-field invariant, keeping the 50-field invariant and every
other target unchanged. Exactly those three types must fail.

```bash
test "${pin:0:8}" = dd41cec8
sed 's/SSA[.]Vdd41cec8[.]/SSA.V6807f849./g' "$t/dd41cec8.tsv" > "$out/late.tsv"
if lake env "$out/check" verify-dd41cec8 "$out/source.jsonl" \
    "${maps[@]:0:11}" "$out/late.tsv" "$m" > "$out/late-results.tsv" 2> "$out/error"; then exit 1; fi
grep -F '3 mismatches among 21726 occurrences of 21718 names in 958 modules' "$out/error"
diff <(grep -F 'SSA.Vdd41cec8.' "$t/dd41cec8.tsv" | cut -f1 | sort) \
     <(awk -F '\t' '$6 == "different" {print $3}' "$out/late-results.tsv" | sort)
```

### What if the step theorem omits the marking?

At `710257e1` omit the new target for `backStepOk`. This leaves
the preceding target with no parameter for the marking. Its binders
must fail the comparison.

```bash
test "${pin:0:8}" = 710257e1
awk -F '\t' '$1 != "SSA.SC.Pool.backStepOk"' "$t/710257e1.tsv" > "$out/early.tsv"
if lake env "$out/check" verify-710257e1 "$out/source.jsonl" \
    "${maps[@]:0:13}" "$out/early.tsv" "$m" > "$out/early-results.tsv" 2> "$out/error"; then exit 1; fi
grep -F '1 mismatches among 21797 occurrences of 21789 names in 960 modules' "$out/error"
awk -F '\t' '$3 == "SSA.SC.Pool.backStepOk" && $5 == "SSA.V6807f849.SC.Pool.backStepOk" && $6 == "binders" {ok=1}
  END {exit !ok}' "$out/early-results.tsv"
```

### Can the revised forward relation replace the first one?

At `9a240ab8`, deliberately redirect the four historical names to
the edition at `c314fd3e`. The comparison must reject the shape of
the constructor, two projections and the bodies of two propositions.

```bash
test "${pin:0:8}" = 9a240ab8
sed 's/SSA[.]V9a240ab8[.]/SSA.Vc314fd3e./g' "$t/9a240ab8.tsv" > "$out/new.tsv"
if lake env "$out/check" verify-9a240ab8 "$out/source.jsonl" \
    "${maps[@]:0:14}" "$out/new.tsv" "$m" > "$out/wrong.tsv" 2> "$out/error"; then exit 1; fi
grep -F '5 mismatches among 21863 occurrences of 21855 names in 962 modules' "$out/error"
awk -F '\t' '$6 == "different" || $6 == "kind" || $7 == "different" {print $3, $6, $7}' \
    "$out/wrong.tsv" | LC_ALL=C sort | diff -u - <(cat <<'EXPECTED'
SSA.SC.Pool.FwdAt.heap different -
SSA.SC.Pool.FwdAt.mk kind -
SSA.SC.Pool.FwdAt.phase different -
SSA.SC.Pool.FwdMoveOk same different
SSA.SC.Pool.FwdStartOk same different
EXPECTED
)
```

### Does the earlier move condition suffice?

At `77bedd6d` omit the changes to the inherited-move case and
its dependents. The comparison must reject **both** changed
propositions. The earlier case is sufficient in one direction
by [`restrictBase`](../../../Silmaril/SSA/KrishnaswamiForwardGuard/Comparison/Thms.lean).
That implication does not identify the two statements.

```bash
test "${pin:0:8}" = 77bedd6d
grep -F givenChainOk "$t/77bedd6d.tsv" > "$out/omitted.tsv"
if lake env "$out/check" verify-77bedd6d "$out/source.jsonl" \
    "${maps[@]:0:26}" "$out/omitted.tsv" "$m" > "$out/wrong.tsv" 2> "$out/error"; then exit 1; fi
grep -F '2 mismatches among 22203 occurrences of 22195 names in 985 modules' "$out/error"
awk -F '\t' '$7 == "different" {print $3, $6, $7}' "$out/wrong.tsv" \
  | LC_ALL=C sort | diff -u - <(cat <<'EXPECTED'
SSA.SC.Pool.FwdMoveEnvOk same different
SSA.SC.Pool.FwdMoveOk same different
EXPECTED
)
```

### Which copy of a generated equation does a proof use?

[MergeOwners.lean](MergeOwners.lean) runs on the Silmaril toolchain.
Starting from every module newly imported between `710257e1` and
`eacde6ef`, it follows constant references through types and private
proofs. For each active name it checks the reported owner, every
copy in the module data and the constant selected by Lean. A check
of the reported owner alone can miss a difference between proofs
of the same equation.

```bash
lake build --wfail +Silmaril.SSA.KrishnaswamiEacde6ef.Thms
for order in forward reverse; do
  lake env lean -DwarningAsError=true -DautoImplicit=false \
    --run tests/ssa/cumulative/MergeOwners.lean "$order"
done
```

The first order uses the cumulative import. The second loads the
partial equivariance, guarded merge and forward simulation families
first. A difference in any active copy fails the audit, even for an
equation generated by Lean. Both orders cover 10,791 active names and 1,547 identical repeats.
They report 96 names with multiple
proofs **outside** these dependencies. Append `--details` to list
the names and their originating modules. The check requires that both
copies originate in the preceding import, have the same universe
parameters and type, and are theorems named `eq_def`, `eq_N` or
`congr_eq_N` for a number `N`. [Closure.lean](Closure.lean) checks
the axioms of the individual proofs. The owner check concerns the
imports above and makes no claim about unrelated combinations.

For the next edition, use the following two orders.

```bash
lake build --wfail +Silmaril.SSA.Krishnaswami4e6bef02.Thms +Silmaril.SSA.GuardedLiberalJoin.Detach.Thms
for order in probes-forward probes-reverse; do
  lake env lean -DwarningAsError=true -DautoImplicit=false \
    --run tests/ssa/cumulative/MergeOwners.lean "$order"
done
```

This keeps the same baseline at `710257e1` and includes every
module added by the eight probe and continuation inventories. Both
orders include Silmaril’s independent `GuardedLiberalJoin.Detach`
and its dependencies, including the orphan proofs. The second
loads this family and the author families in reverse order
before the cumulative root. The traversal follows inductive
constructors and recursor rule bodies too. Both orders check every copy of
12,738 active names. The 2,320 identical repeats include
the orphan proof’s `SSA.Pool.Cfg.withTbl.eq_1` and the
detach proof’s `SSA.Pool.Tbl.nil.eq_1`. These are generated
theorems for operations in earlier imports. The [S4 client
replay](../forward-s4/Replay.lean) can check the same libraries
by adding `Silmaril.SSA.GuardedLiberalJoin.Detach.Thms` and
`Silmaril.SSA.Krishnaswami4e6bef02.Thms` to its arguments. The
96 earlier names with differing proofs are still outside these
dependencies. The check is specific to these imports.

## Compare a later source revision

Reuse the exporter, comparison of expressions and regression fixture.
Keep the frozen inventory checks above intact. For a new revision,
record its commit, Lean tree, compiler and library versions. Make
a separate name map, list of public families and joint import.
Check the source rule enumeration and the generator in `MetaRules`
before setting the expected constructor counts. A reused rule name
can have different premises.

Derive the new counts and fingerprints from the **source** inventory.
Include the declaring module and line for every occurrence, the raw
dependency edges and the additional names and kinds reached after
expansion. Review new helper kinds, non-public targets and external
translations individually. A diagnostic report alone cannot certify
a new revision. Run the strict comparison, the full axiom audit and
fresh kernel replay with the new public root. Then rerun the frozen
tests with their original root and maps.

# Checking and updating the SSA inventory

Use the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md),
[region map](../../../../regions.toml), [design](../../../design.md)
and [axiom policy](../../../../policy.toml). No upstream checkout
is required to build Silmaril.

## Source results

| Revision of Neel Krishnaswami’s *ssa-v2* | Lean roots replayed with `--fresh` | Local modules | Constant entries | Theorem entries |
| --- | --- | ---: | ---: | ---: |
| `80df7eaef18731316a51ccf036a32b6eb662b033` | `SSA`, `SSA.Std.MetaRewrite` | 496 | 25,761 | 15,655 |
| `f4d0142fc14b788b7cc31f27f23a5ffd5a797fcb` | `SSA` | 499 | 25,908 | 15,743 |
| `d1494333cdbf1412c581fc17c0801ef1df2bce21` | `SSA`, `SSA.Thread.PoolUnbridgeOrder` | 503 | 25,993 | 15,811 |

All built under the source lockfile with Lean 4.34.0, with warnings.
Fresh kernel replay passed. For every constant entry in the indicated
local modules, transitive axiom collection found at most
`propext`, `Classical.choice` and `Quot.sound`. Entry counts include
generated auxiliaries, repeated names and structure projections.
A projection such as `SSA.Ref.PoolThreadLaws.forkJoin` is classified
as a theorem by Lean and **takes the law package as a premise**.
Counting such projections would substantially overstate coverage.

In a clean source checkout, use the following commands from its root.
The last two checks apply to the reference revision. The generator
reproduces `Ref.Sound` byte for byte. Regenerating the link tables
in a disposable copy left the notes unchanged.

```sh
set -eu
test "$(git rev-parse HEAD)" = 80df7eaef18731316a51ccf036a32b6eb662b033
(cd lean && lake build +SSA +SSA.Std.MetaRewrite &&
 lake env leanchecker --fresh SSA &&
 lake env leanchecker --fresh SSA.Std.MetaRewrite)
tmp=$(mktemp)
python3 lean/tools/gen_sound.py "$tmp"
cmp "$tmp" lean/SSA/Ref/Sound.lean
rm "$tmp"
# This generator writes notes in place. Use a disposable checkout.
python3 notes/concurrent/mklinks.py
git diff --exit-code HEAD -- notes/
```

For later revisions use their own checkouts and the indicated roots.
No change to either toolchain, package manifest or upstream source
is needed for the comparison.

## Silmaril results

The target snapshot is `7ab2528c7ac36a96fae32403d3f442194353ac0c`
with Lean `nightly-2026-11-05`. Count only the public headers
corresponding to source paths. Internal subdivisions such as `Part1`
and independent Silmaril developments do not add source topics.

| Group | Matching topics at this revision | Representative public declaration |
| --- | ---: | --- |
| Cat, Iter, Lab, EEC, Trans, Complete | 68 of 68 | [`SSA.Eqv.iff_C`, `SSA.LEqv.iff_D`](../../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean), [`SSA.LEqv.iff_interp`](../../../../Silmaril/SSA/Krishnaswami/Complete/Complete/Thms.lean) |
| Lex, Ord | 33 of 33 | [`SSA.Rgn.back_tr`](../../../../Silmaril/SSA/Krishnaswami/Lex/Back/Thms.lean), [`SSA.Ord.Iface.Der.reg_eqv_general`](../../../../Silmaril/SSA/Krishnaswami/Ord/DC2/Thms.lean) |
| Model | 10 of 24 | [`SSA.KleisliModel.exists_elgotModel`](../../../../Silmaril/SSA/Krishnaswami/Model/KleisliModel/Thms.lean) |
| Nom, Dom, Tree, Run, Ghost | 44 of 44 | [`SSA.Machine.Triple.frame`](../../../../Silmaril/SSA/Krishnaswami/Run/Frame/Thms.lean) |
| Par, Ref, Seg, Thread, Conc, Std | 0 of 326 | See [assertions](assertions.md) and [threads](concurrent.md). |

At this revision **155 of 495** topics have matching imports. The 14
remaining Model topics concern heaps, parallel execution and RA.
The other 326 are Par (50), Ref (20), Seg (29), Thread (114),
Conc (88) and Std (25). The aggregate import and the seven supporting
files are accounted for separately in [files.tsv](files.tsv).
The public import path is the API, even when declarations move among
the files it re-exports.

### Verified at the target snapshot

- [x] All 155 corresponding public headers built with
  `lake --wfail build` and the target lockfile. An import of the
  whole set passed fresh kernel replay. The axiom audit over
  443 Silmaril modules and 16,959 constant entries found only the
  permitted axioms.
- [x] Of the 217 entries in [declarations.tsv](declarations.tsv),
  **86** belong to these 155 topics. A fresh client resolved all
  86. Their universe parameters and types, printed from the two
  elaborated environments with binder names and metadata removed,
  matched. This check covers **types of selected declarations**.
  It neither compares all bodies nor validates interpretations of
  informal claims. For the wider type and body comparisons see the
  [sequential port](https://github.com/hiloopai/silmaril-lean/pull/12146)
  and [model and SSA port](https://github.com/hiloopai/silmaril-lean/pull/12152).
- [x] Checked the three syntax files against the source. The imports
  and visibility changed, and the proof of `SSA.Tm.up_pure` moved
  behind its public theorem. `SSA.Rgn.ren_id`, originally in both
  `Ord.RegRen` and `Ord.Strict`, is shared in the port.
- [ ] Check remaining topics against the source as they become
  available. Rerun the import inventory below before interpreting
  any historical count as a current gap.

### Additional public headers

At `d1f6548523b5e1b19fc97c5cd5f6e4cb1452fa79` there are **231**
matching topics. The [parallel port](https://github.com/hiloopai/silmaril-lean/pull/12162)
adds the 14 Model topics, all 20 Ref topics and 42 Par topics,
including [`SSA.Ref.Der.sound`](../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Thms.lean)
and [`SSA.raW_par_mono`](../../../../Silmaril/SSA/Krishnaswami/Model/RARefine/Thms.lean).
At this snapshot the 264 missing imports comprise eight
`Par.GhostAlong*` topics, Seg, Thread, Conc and Std. The additional
headers and [independent comparisons](integration.md) were outside
the 155-topic build above. See the port’s own checks for that scope.

## Checking a Silmaril checkout

From the repository root, this prints the present and missing public
imports in dependency order. Use a clean checkout so that file presence
reflects the revision being checked.

```sh
python3 - <<'PY'
import csv
from pathlib import Path
ledger = Path("docs/projects/compilers/ssa-v2")
with (ledger / "files.tsv").open() as f:
    topics = [r for r in csv.DictReader(f, delimiter="\t")
              if r["path"].startswith("lean/SSA/")]
assert len(topics) == 495
for r in sorted(topics, key=lambda r: (int(r["depth"]), r["path"])):
    topic = Path(r["path"]).relative_to("lean/SSA").with_suffix("")
    header = Path("Silmaril/SSA/Krishnaswami") / topic / "Thms.lean"
    name = ".".join(header.with_suffix("").parts)
    print("present" if header.is_file() else "missing", name, sep="\t")
PY
```

For a single topic, build and inspect the statements in a fresh client.
The following example checks the two indexed completeness results.

```sh
set -eu
root=Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
lake --wfail build "+$root"
lake env leanchecker --fresh "$root"
lake env lean --stdin <<'LEAN'
module
import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms
#check @SSA.Eqv.iff_interp
#check @SSA.LEqv.iff_interp
#print axioms SSA.Eqv.iff_interp
#print axioms SSA.LEqv.iff_interp
LEAN
```

For the transitive audit, feed the following to `lake env lean --stdin`
in the source `lean/` directory. For Silmaril replace the two source
imports with the public target headers under examination and replace
the `SSA` module prefix in the filter with `Silmaril`. This also
audits the imported proof modules. Check the set of modules against
the inventory so that a missing import cannot pass unnoticed.

```lean
import Lean
import SSA
import SSA.Std.MetaRewrite

open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`SSA).isPrefixOf m then
      let entries := env.header.moduleData[i]!.constants
      IO.println s!"{m}\t{entries.size}"
      for c in entries do
        for a in (← collectAxioms c.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{c.name} depends on {a}"
```

## Updating a result

1. Identify the note, section or local rule number and revision. Keep
   the pin’s file and section indices stable. Record a later correction
   with its own revision and the hypothesis or conclusion that changed.
2. Identify the defining topic, public import, declaration, all
   premises and the observations compared. Include inverse directions
   only when proved. If replacing a construction with an existing
   one, give the comparison map and a theorem about its interpretation.
3. Verify names **and types**. For a definition, compare its computation
   rules or body. Discharge law fields with proofs for an actual model.
   Include a legal input for a guarded rule and a separating example
   for a restriction. Give a countertheorem for a false claim.
4. Record build and replay roots, axiom audit, target commit and
   any outstanding cases next to the checked item. Rerun the
   [source checks and full regression suite](../../../../AGENTS.md)
   with `make check` for a library release.

The [Lake globs](../../../../lakefile.toml) cover `Silmaril.SSA.+`
and `Silmaril.Proofs.SSA.+`. Keep the reusable port in SSA, with
dependencies on Prelude, Semantics and Logic. Calculi and Machine may
each use SSA. Neither may import the other under the stated region
map. Process can use Machine but has no direct SSA dependency.
A [course](../../../../Silmaril/Courses/ConcurrentSSA/Sail/Thms.lean)
can illustrate the combined theories as a leaf. A library comparison
needing additional imports requires a deliberate dependency decision.
Keep paper views as leaves and proof imports out of executable closures.

# Conway Life universality

`Silmaril.Automata.CA.Life.Universality.Thms` proves
`Silmaril.Automata.CA.Life.exists_universal_layout`. It uses the B3/S23
`rule` of `Silmaril.Automata.CA.Life.Defs` on the entire integer plane.
The proof matches the eight offsets with LeanTheory's Moore neighborhood
and lifts one-step agreement to every generation. The sparse Silmaril
evaluator represents that same evolution.

The theorem fixes a finite layout, an input origin, a halt cell and an
output ray. Its executable `UniversalLayout.seed` adds a four-cell block at
the diagonal displacement `Nat.pair (Encodable.encode code) input`. The
theorem proves that a Mathlib-computable encoder of finite bit windows
represents those exact seeds. It supplies the fixed layout existentially.
The source language is Mathlib's `Nat.Partrec.Code`, and the proof uses
a counter program with unrestricted natural-valued registers. The block
position provides unbounded memory on each register lane.

The halt cell is live at some generation exactly when the partial
recursive computation is defined. The separate output clause guarantees
that, after some generation, `UniversalLayout.readOutput` returns the
computed value at every subsequent generation. Reading at the first halt
signal would require an additional synchronization theorem.

## Checking

```sh
lake build --wfail +Silmaril.Automata.CA.Life.Universality.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/automata/life-universality/Audit.lean
```

The [Life universality source check](../../.github/workflows/life-universality.yml)
checks that the retained tag resolves to the manifest's SHA, fetches the
dependency in a fresh checkout, builds with Lake's artifact cache disabled,
and runs the audit. The audit imports the private
declaration bodies on Lean's default trust level and traverses their types,
values and recursor rules. It starts with all declarations in the imported
LeanTheory and Silmaril CA modules and accepts only `propext`,
`Classical.choice` and `Quot.sound` as axioms. The dedicated universality header reaches LeanTheory through
private imports of its proof modules.

For pull requests, the workflow checks the retained pin before deciding
whether the cold build and audit are in scope. It recognizes additions of
simple standalone executable registrations under `tools/`, whose sources
are outside the sparse checkout. It also recognizes additions of region
submodule globs to the `Silmaril` library when they match neither the explicit
Life target nor any of its transitive imports. Lake queries the import graph
from source with compilation and artifact caching disabled. The glob path
also uses Lake's build-time module lookup to require exactly one workspace
provider per name in that graph and for the target. The import query follows
one provider, while the build checks all providers. A multiple-provider name
in the graph therefore takes the full path, including if an earlier change
to dependencies or Lake configuration introduced the overlap. Both cases
allow a concurrent Makefile edit, and the glob case allows a concurrent
`regions.toml` edit. Aggregate CI checks the Makefile and region rules.

The glob path recognizes the reviewed Lean and Lake commit in
`tests/automata/life-universality/source_scope.py`. When updating it, review
that Lake's source graph still includes the first provider of every resolved
import and that the build's provider lookup agrees with the scope probe.
Update the commit pin and re-run the two-provider regression and the hosted
glob replay. The executable scope does not use this Lake API.

The workflow uses the event's base SHA when it matches the first parent of
the checked-out test merge. A mismatch, unknown scope, change to proof
inputs, matching push to `main`, or manual dispatch runs the cold build and
audit. The job summary records the source-pin result and the scope decision
or the cold build and audit results.

GitHub can cancel pending and running duplicates when they share the pull
request, test merge SHA, event head SHA and event base SHA. Admission order
can differ from event order. Each surviving run applies the checks above.
Different revisions, incomplete pull request payloads, main pushes and
manual dispatches run independently.

## Sources

- Siddhartha Gadgil and LeanTheory contributors, Apache-2.0. The reduction
  through counter machines and the Life simulation come from the upstream
  `LeanTheory.Theory.Life.Computation` at
  `72c23d179c936f45f9674613b8604dc171f5de83`. The theorem here uses the
  same counter-program witness and `life_computes_single` to expose its
  explicit seed construction. [Upstream theorem](https://github.com/siddhartha-gadgil/GameOfLife/blob/72c23d179c936f45f9674613b8604dc171f5de83/LeanTheory/Theory/Life/Computation.lean)
  · [Upstream CI](https://github.com/siddhartha-gadgil/GameOfLife/actions/runs/43796153210/)
- The source dependency at `ec6d5e7f0b3f13ebffc75ded568db5cd22d6e82b`
  contains the Life proof import closure and retains upstream's license
  notices. The port marks seven proof-only footprints noncomputable and
  adapts one separation lemma to the current Mathlib representation of
  `Set`. It uses the same Lean and Mathlib pins as Silmaril. Keep the annotated
  tag `lean-theory-life-72c23d1-silmaril.1` permanently. Do not delete or move it.
  Lake pins the commit SHA, and the tag keeps that SHA reachable even if the
  dependency branch is retired. [Retention tag](https://github.com/hiloopai/silmaril-lean/tree/lean-theory-life-72c23d1-silmaril.1)
  · [Pinned source port](https://github.com/hiloopai/silmaril-lean/tree/ec6d5e7f0b3f13ebffc75ded568db5cd22d6e82b)
  · [Apache-2.0 notice](../../NOTICES/lean-theory/LICENSE)
- The sliding-block construction follows the line from Dean Hickerson's
  register and Paul Chapman's Life Universal Computer to the treatment of
  universal computation in Johnston and Greene's *Conway's Game of Life*.
  [Hickerson's sliding-block memory](https://web.archive.org/web/20160315054119/http://www.radicaleye.com/lifepage/patterns/sbm/sbm.html)
  · [Chapman's Life Universal Computer](https://web.archive.org/web/20160424192345/http://www.igblan.free-online.co.uk/igblan/ca/)
  · [Johnston and Greene, chapter 9](https://doi.org/10.5281/zenodo.6097284)

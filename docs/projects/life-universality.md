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

On pull requests that only add simple standalone executable targets under
`tools/` to `lakefile.toml`, the workflow checks the retained pin and scopes
the proof build to changes in its inputs. The added executable roots cannot
select the explicitly named Life module, and their sources are outside the
sparse checkout. A concurrent Makefile edit is allowed because the check
invokes Lake directly. The workflow uses the event's base SHA only when it
matches the first parent of the checked-out test merge. A mismatch or missing
base takes the full path. The workflow also builds cold and audits when proof
inputs change, a matching push reaches `main`, or the workflow is dispatched
manually. The job summary records the source-pin result and either the scoped
decision or the cold build and audit results.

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

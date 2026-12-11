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

The audit imports the private declaration bodies on Lean's default trust
level and traverses their types, values and recursor rules. It starts with
all declarations in the imported LeanTheory and Silmaril CA modules and
accepts only `propext`, `Classical.choice` and `Quot.sound` as axioms. The
dedicated universality header reaches LeanTheory through private imports of
its proof modules.

`make check` runs both commands, in its `check-runtime-rvsdg` group, when
`Silmaril` or a `Silmaril.Automata.CA` or `Silmaril.Proofs.Automata.CA`
module is in scope. A pull request therefore checks them through
[`make scope`](../../ci.md) whenever its diff reaches the Life import closure,
including Lake configuration, manifest and toolchain changes. A change to
`tests/automata/life-universality` selects the full scope. Main pushes and the
nightly run check them in full. These builds reuse Lake's artifact cache.

The [Life universality cold build](../../../.github/workflows/life-universality.yml)
runs nightly and by manual dispatch. It checks that the retained tag
resolves to the manifest's LeanTheory SHA. In a fresh sparse checkout, it
fetches that dependency, checks that it has no build outputs, builds the
target with Lake's artifact cache disabled, and runs the audit. The build
takes 60–96 minutes on a standard runner. A pull request that changes
`lake-manifest.json` runs only the retained-pin check, which takes seconds.
To check a branch cold before merging, dispatch the workflow on it:

```sh
gh workflow run life-universality.yml --ref <branch>
```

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
  · [Apache-2.0 notice](../../../NOTICES/lean-theory/LICENSE)
- The sliding-block construction follows the line from Dean Hickerson's
  register and Paul Chapman's Life Universal Computer to the treatment of
  universal computation in Johnston and Greene's *Conway's Game of Life*.
  [Hickerson's sliding-block memory](https://web.archive.org/web/20160315054119/http://www.radicaleye.com/lifepage/patterns/sbm/sbm.html)
  · [Chapman's Life Universal Computer](https://web.archive.org/web/20160424192345/http://www.igblan.free-online.co.uk/igblan/ca/)
  · [Johnston and Greene, chapter 9](https://doi.org/10.5281/zenodo.6097284)

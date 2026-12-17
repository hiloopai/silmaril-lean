# Renaming nonterminating SC runs

**Neel Krishnaswami proved (D4).** Suppose a pool beside a named
environment can run with infinitely many marked moves. Under the
equivariance, support and knowledge conditions below, it can do so
with all newly known names in **any prescribed infinite set**. The same
restriction is possible for pool-only divergence. The proofs give a
renaming witness at each state.

This is an additive port of Krishnaswami’s *ssa-v2* at
`4a624ed5280b4ac5e75b33e45f8e074778a19d78`, 2026-12-17.
See the [author notice][notice] and the [uniformity question][ledger].
The system and pool theorems are his. Silmaril supplies the split
headers, compatibility exports, [clients][clients] and source checks.

## What is preserved

Import [`Silmaril.SSA.KrishnaswamiRenameRun.Thms`][api].
For the general theorem, the [system header][sys] alone suffices.

| Author API in `SSA.Sys` | Meaning |
| --- | --- |
| [`into S P`][defs] | Every step and move must land in `P`. Bottom is unchanged. `Reach.into_mem` accounts for a path of length zero. The three `of_into` theorems forget the restriction. |
| [`Renames S act nm K`][defs] | Permutations compose and map the finite known set `nm`. At a state in `K`, fixing its known names fixes the state and gives a simulation of the system by the permutation. Transitions from `K` preserve `K` and increase knowledge by inclusion. |
| [`Renamed S act nm s₀ F good u`][defs] | `nm u ⊆ nm s₀ ∪ F`. There exist a state `v` reachable from `s₀` in `S` with `good v`, and a finite permutation fixing `nm s₀` pointwise, whose action on `v` gives `u`. |
| `Inf.rename` and `Div.rename` | From `K s₀`, infinite `F` and the respective observation at `s₀`, obtain the same observation at `s₀` in `S.into (S.Renamed act nm s₀ F good)`. Here `good` is `S.Inf` or `S.Div` respectively. |

`Inf` expresses the existence of infinitely many marked moves.
`Div` permits infinitely many steps or finitely many steps to bottom.
The generic `Sim.move` requires a marked move to remain marked. It
allows an unmarked move to become marked. The SC simulation
[`sys_smul`][old] uses the original mark in both cases.

The proof works one finite piece at a time. `exists_perm_into` agrees
with the previous permutation on a finite set and sends the new names
of a second finite set into `F`. `Renames.act_congr` and `extend`
preserve the state at the boundary. `reach`, `bound_mono` and
`reach_into` carry the bound through the intervening path to the
next marked move. Divergence needs only a single step or bottom.

**The witnesses are statewise.** There is no input trace in `Sys.Inf`.
The result does not specify a particular schedule, a single original
infinite trace, or one finite permutation for the entire run.
See [infinite marked runs as sequences](krishnaswami-sys-seq.md) for the positionwise form.

## Pool hypotheses and the script observer

The [pool header][pool] provides `SSA.SC.Pool.renames_sys`,
`Infs.rename`, `Div.rename_pool` and `Infs.within`. Exports in
`SSA.Pool` preserve field notation on the existing types.

- Supply `M.Equivariant`, equivariance of formula satisfaction and
  `NomSepAlg.W1` for the world. `W1` enters through `Known.step`.
- Supply `Known E D σ q`. This includes `E.Named D` and support of
  both `σ` and `q` by `D`.
- Supply an infinite `F` and the observation to be preserved.
  The earlier proposal at `efc4d371` asked for `NoInvent` and
  disjointness of `F` from `D`. Neither is a premise here.

`Infs.within` retains just the bound on scheduler knowledge. Made
names are learnt and fresh for the current knowledge, which contains
`D`. Hence each made name belongs to `F`. To leave infinitely many
names unused, choose `F` with **infinite complement**. The
`infinite_reserve` client proves that `Fᶜ \ D` is then infinite and
disjoint from the knowledge at every reachable state of the restricted
system.

The independent [Silmaril (T1) proof][t1] characterizes when a projected
word or stream has a named observer. Its cursor remembers the names
made or given so far, as well as its initial names. In `script_within`,
visibility and the renamed cursor’s exact support supply the observer
fields of `Known`. The client separately asks for pool support and
an infinite marked run beside that observer. It applies Krishnaswami’s
`Infs.within` on the standard heap. Every observer read is marked.
Genuine progress by the outside environment still needs its own test.

In `notes/concurrent/refinement.md` §4.15, “Unif: in Lean”
(lines 3998–4049), Krishnaswami leaves open whether this form suffices
for the whole script and loop argument. The next one-way token
invariant (X-one) is a proposal there, restricted to returns by
threads known initially. The amended cut and join, the loop limit,
the loop’s `divAt` argument and unrestricted `Unif` do not follow
from this port. The soundness premises `hU` are unchanged.

## Source and checks

The [inventory][delta] gives SHA-256 hashes of all four changed Lean
files since `efc4d371f26243b144b542219110dfae3b6fc4c4`.
Intermediate `cbfc68da` has the same Lean tree as the base.
At the new pin the Git trees are
`f7975c7b5aef58185eaee5e3e2c95f0dab0282e3` for `lean/` and
`ba1876d3a47def24a1cdeefbcc0581a9b612f251` for `notes/`.

| File under `lean/SSA/` | Added declarations |
| --- | --- |
| `Generic/Machine/Run/SysRename.lean` | 3 definitions including the structure, 12 theorems |
| `SC/Thread/PoolRenameRun.lean` | 4 theorems |
| `Generic.lean` and `SC.lean` | One import apiece |

The [source check][gate] reads both Git revisions without changing the
checkout. It verifies the file inventory, import-only changes and
refinement note digest, then elaborates both unsplit files against
released Silmaril headers in a temporary directory. The [comparison][audit]
checks source constants, universes, signatures, proof bodies and direct
forwarding. It accounts for moved proof names and generated binder scopes.
This checks the two additions against the shared dependencies. It does
not rebuild the entire author project.

```lean
module
import Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms

open SSA SSA.Nom

example {A St : Type*} {S : Sys St} {act : FinPerm A → St → St}
    {nm : St → Finset A} {K : St → Prop} {s : St} {F : Set A}
    (r : S.Renames act nm K) (k : K s) (inf : F.Infinite) :
    (S.into (S.Renamed act nm s F S.Div)).Div s ↔ S.Div s :=
  ⟨Sys.Div.of_into, Sys.Div.rename r k inf⟩
```

```sh
k=Silmaril.SSA.KrishnaswamiRenameRun.Thms
d=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$k +Silmaril.SSA.NamedRunScripts.Thms +Silmaril.SSA.PoolScripts.Standard.Thms"
for f in "$d/RenameRun.lean" tests/ssa/named-run-scripts/Client.lean tests/ssa/named-run-scripts/Stream.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$d/RenameRunAudit.lean"
lake env lean -DwarningAsError=true --run "$d/ClosureAudit.lean" 2 KrishnaswamiRenameRun
lake env leanchecker --fresh "$k"
node "$d/check_docs.cjs"
```

For the source comparison, set `SSA_V2` to a local Git checkout
containing the pinned objects and run
`lake env python3 tests/ssa/krishnaswami/check_rename_run.py "$SSA_V2"`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[ledger]: current.md#uniformity-and-loop-simulation
[api]: ../../../Silmaril/SSA/KrishnaswamiRenameRun/Thms.lean
[sys]: ../../../Silmaril/SSA/KrishnaswamiRenameRun/Run/SysRename/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiRenameRun/Run/SysRename/Defs.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiRenameRun/Thread/PoolRenameRun/Thms.lean
[old]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolRename/Thms.lean
[t1]: comparisons/named-run-scripts.md
[delta]: delta-rename-run.tsv
[clients]: ../../../tests/ssa/krishnaswami/RenameRun.lean
[gate]: ../../../tests/ssa/krishnaswami/check_rename_run.py
[audit]: ../../../tests/ssa/krishnaswami/RenameRunAudit.lean

# Infinite marked runs as sequences

**Neel Krishnaswami proves that `S.Inf s` holds exactly when there is
one sequence of states starting at `s`, with a transition at every index
and marked moves arbitrarily far along the sequence.** This is (L0) in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15, revision
`25ea548207a0332595ca5f20451eb4aef9db2073`.
See the [author notice][notice].

Use the [source header][source] for Krishnaswami’s five declarations.
The [umbrella][api] also exports Silmaril’s data interface and proofs
about a **specified** run or mark position.

## Reading a sequence

In the [existing system][system], `S.tr x y` means an internal step
or an environment move with either Boolean mark. The same endpoints
can admit several transitions. A mark at position `j` means
`S.move (f j) true (f (j + 1))`. For each `i` there must be such a
`j ≥ i`. Index zero is eligible. There is no fairness, determinism,
finite branching or bound on the gaps in this statement.

| Krishnaswami’s name in `SSA.Sys` | Use |
| --- | --- |
| [`Near`][near] | `S.Near n s` allows exactly `n` transitions before a marked move whose target satisfies `Inf`. Earlier marks are allowed. |
| `Inf.near` | From `h : S.Inf s`, obtain some such distance. |
| `Inf.exists_seq` | Obtain the sequence, its initial state, its transitions and its cofinal marks. |
| `Inf.of_seq` | Given the transitions and cofinal marks, conclude `S.Inf (f i)` at **every** index. |
| `inf_iff_seq` | Pass between the two descriptions at the start. |

In [Krishnaswami’s proof][proof], each state carries a countdown to a
designated mark. Choice fixes successors. A positive countdown drops
by one, and at zero the next move is marked and a new countdown begins.
From position `i` with countdown `n` the move at `i + n` is marked.
Conversely, the range of a sequence supplies an invariant for `Inf`.
From any position a finite prefix reaches a mark and its target is
back in the range.

## Keeping the run fixed

Silmaril’s [`MarkedSeq`][data] bundles `state`, `start`, `tr` and
`cofinal`. The [sequence rules][rules] make the following reasoning
available without unfolding the greatest-set definition of `Inf`.

- Use `inf_iff_markedSeq` to obtain a witness of `S.MarkedSeq s` in a
  proof. For a fixed witness `r`, use `r.drop i` for its suffix,
  `r.reach hij` for an interval and `r.inf i` for its continuation.
- `near_iff_markedSeq n` characterizes `Near n` by a sequence marked
  **at index n**. The [proof][independent] prepends the specified
  transitions in one direction and removes them in the other.
  `r.near` reads this distance from a mark on a suffix.
- `Sim.lift_markedSeq` takes a one-transition simulation, related
  starting states and a source sequence. It gives one target sequence
  related at every index and preserves **every** source mark at its
  original index. At ambiguous endpoints the proof lifts the marked
  move when available. It uses choice for successors. Extra target
  marks are allowed. `Sim.near` preserves a specified distance.

```lean
module
import Silmaril.SSA.KrishnaswamiSysSeq.Thms

open SSA

example {St : Type*} {S : Sys St} {s : St}
    (r : S.MarkedSeq s) {i k : ℕ} (hm : r.marked (i + k)) :
    S.Reach s (r.state i) ∧ S.Near k (r.state i) := by
  have hr := r.reach (Nat.zero_le i)
  rw [r.start] at hr
  exact ⟨hr, r.near hm⟩
```

The [counter client][client] has internal steps everywhere and marked
moves at the positive squares. It proves the exact set of distances
from zero and arbitrarily long gaps on **every** witnessing sequence.
A second counter records which transition was taken. One simulated
run records all the square marks. Removing the moves leaves a system
with `Div` and without `Inf`.

The [renaming client][rename] uses [Krishnaswami’s (D4)](krishnaswami-rename-run.md).
A fixed permutation that fixes the initial known names transports a
given sequence pointwise. For an arbitrary infinite name supply,
`Inf.rename` instead yields an existential run. The client proves
`Renamed` at every position including zero. Its underlying reachable
state and permutation may vary by position.

## Scope of (L0)

In the note’s proposed stage (4b), a later binding can determine a
choice at an earlier boundary. The sequence makes the future states
of one run available. The transitions remain propositions. There is
no unique label, binding history or algorithm for selecting a run.
Krishnaswami lists (L0) as proved and the reading of bindings as
outstanding. This import supplies neither the lazy and liberal
environments nor the stage coinduction or the full `Unif` theorem.

## Provenance and checks

The [source digest](delta-sys-seq.tsv) and [declaration map](sys-seq-names.tsv)
cover the new file relative to `e274cab7fdcc7258dbd1e2fc2fb546ba56e51269`.
The generic source root adds its import. The only SSA dependency is
`Generic/Machine/Run/Sys.lean`, identical to the [earlier source](delta-bridge.tsv)
at SHA-256 `4c8253338eca5cbeda129a942f0c44a6b6a4801ee086930ebb149c3e5343b62e`.
All five names are new and retain their original spelling. The three
longer proofs live under `SSA.Sys.Proofs`, with two field applications
of `near` written as explicit applications. Earlier imports are unchanged.

The [audit][audit] compares compiled declarations using separate
environments. Its `--author` and `--port` outputs agree byte for byte
for the five declarations and seven generated helpers, using the
author’s Lean 4.34.0 and the Silmaril toolchain. The dump retains
types, bodies, universes and binder kinds, removes metadata and
macro scopes on binder names, and restores unsplit names. The audit
checks the three forwarding theorems separately.

Run the following from the repository root. The last comparison
uses the SHA-256 of the author’s normalized dump.

```sh
set -eu
m=Silmaril.SSA.KrishnaswamiSysSeq.Thms
t=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiRenameRun.Run.SysRename.Thms"
for client in SysSeq SysSeqRename; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$t/$client.lean"
done
lake env lean --run "$t/ClosureAudit.lean" 1 KrishnaswamiSysSeq
lake env lean --run "$t/SysSeqAudit.lean"
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
dump=$(mktemp)
trap 'rm -f "$dump"' EXIT
lake env lean --run "$t/SysSeqAudit.lean" --port > "$dump"
echo "5a8eb00943d38bc5d8385ff5246ca8e0d97f9c006566cb0f568214ba572a1326  $dump" | sha256sum -c -
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[system]: ../../../Silmaril/SSA/Krishnaswami/Run/Sys/Defs.lean
[near]: ../../../Silmaril/SSA/KrishnaswamiSysSeq/Run/SysSeq/Defs.lean
[source]: ../../../Silmaril/SSA/KrishnaswamiSysSeq/Run/SysSeq/Thms.lean
[api]: ../../../Silmaril/SSA/KrishnaswamiSysSeq/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiSysSeq/Run/SysSeq.lean
[data]: ../../../Silmaril/SSA/KrishnaswamiSysSeq/MarkedSeq/Defs.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiSysSeq/MarkedSeq/Thms.lean
[independent]: ../../../Silmaril/Proofs/SSA/KrishnaswamiSysSeq/MarkedSeq.lean
[client]: ../../../tests/ssa/krishnaswami/SysSeq.lean
[rename]: ../../../tests/ssa/krishnaswami/SysSeqRename.lean
[audit]: ../../../tests/ssa/krishnaswami/SysSeqAudit.lean

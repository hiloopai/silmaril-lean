# Base S7 · Moving a label into a loop

**Neel Krishnaswami**, *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.6 and 6.1 (S7),
`notes/lab-assertions-theory.md` §8.3 and
`lean/SSA/Ref/{Beta,Sound}.lean`. These are new proofs for
the five original `Std.specs`, empty equation table and `HeapTypicality.effects`.

**Neither typing premise of fix naturality is redundant.**
Even a loop that takes the first exit immediately can lose all
typings of the same contract when the parameter map moves across
the loop boundary. Each direction fails from a total typing, and
hence also from its partial version. The positive theorem for
[proofs without read-only invariance](base-s7.md#control-and-ghosts)
holds in both directions.

Write `s` for the exit and `u` for the parameter map. Take
`t = fst stoup` in `Der.fixNat`. Its two sides are exactly
[`direct (u.ssubst s)` and `inside s u`][defs]. The latter retains
the pair and projection inserted by the rule. Krishnaswami’s
`RTm.den_fix_nat` yields `tree` unconditionally.

| Direction or test | [API in `SSA.BasePreservation.LoopNaturality`][api] |
| --- | --- |
| Left → right | [`Release.left`, `no_right`][fail]. Empty-heap exit. The left typing promises determinism and nonblocking. Supply an environment for the negative test. |
| Right → left | [`Read.right`, `no_left`][fail]. Permissive exit. The right typing is total at `Fx.none`. The read requires a particular address. |
| Could another derivation suffice? | Both namespaces give `needs_invariance` at every mode and grade on the typable side. Each `no_equation` excludes every other endpoint opposite the untypable side. |
| Under base parallel composition | [`Read.thread`][read], [`Release.thread`][release] apply the labels in **either** thread beside a unit return. Both spellings satisfy the thread predicate. Only the indicated one has a typing, necessarily partial at `Fx.none`. |

## How to reuse the tests

* [`direct_iff`, `unwrap`][exit] preserve every entry grade and
  the mode on introducing or eliminating the immediate exit.
  Soundness for the first projection gives the input inclusion,
  also for a hidden total variant. Fix β followed by pair β then
  restores the grades via effect transfer.
* [`add`, `drop`][rounds] change any round `t` to or from
  `fst (pair t u)` without a typing of `u`. They keep the mode and
  entry assertions but forget the entry effects.
  [`drop_call`][calls] also retracts this projection at a jump if
  each admitted heap is nonempty and has a run to the empty heap.

In the release example, removing the projection would give the
[impossible folded loop](base-fix-beta.md). In the read example,
removing the immediate exit puts the read inside an observation
of *some* zero cell. The observation uses the whole singleton
heap, so the read must still succeed if the cell is elsewhere.
These examples use ghosts. They leave diagonal recursion, other
effect tables and the [parallel congruence problem](base-par-beta.md)
separate from naturality.

## Public client

```lean
import Silmaril.SSA.BasePreservation.LoopNaturality.Thms

open SSA SSA.Ref SSA.BasePreservation
open SSA.BasePreservation.Escape (Proven)
open LoopNaturality

-- Use the spellings in Der.fixNat, including its inserted projections.
example :
    let s := Invariant.dispose ℕ (Γ := [])
    let u := Invariant.entry ℕ (Γ := [])
    let t : RTm (SSA.Std.model ℕ) [] (.prod (.arr Invariant.loc) (.arr Invariant.loc))
      (.lab (.arr Invariant.loc)) := .fst .stoup
    let L := Invariant.emptyExit ℕ
    let M := LTyR.arr Invariant.loc (Invariant.cell ℕ) Fx.detNb
    Proven (.lab .tot L (.fix (u.ssubst s) t) M) ∧
      ¬ Proven (.lab .part L (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))))
        (M.set .none)) :=
  ⟨Release.left, Release.no_right (Γ := []) () .part .none⟩

example :
    let s := FixBeta.Read.exit ℕ
    let u := see ℕ
    let L := FixBeta.Read.out ℕ
    let M := FixBeta.Read.input ℕ .none
    Proven (.lab .tot L (inside s u) M) ∧
      ¬ Proven (.eqLab L (direct (u.ssubst s)) (inside s u) M) :=
  ⟨Read.right, Read.no_equation .none _⟩

#check Read.thread ℕ false
#check Release.thread (N := ℕ) (Γ := []) () true
#check direct_iff
```

```sh
mod=Silmaril.SSA.BasePreservation.LoopNaturality.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[defs]: ../../../../../Silmaril/SSA/BasePreservation/LoopNaturality/Defs.lean
[api]: ../../../../../Silmaril/SSA/BasePreservation/LoopNaturality/Thms.lean
[exit]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Exit.lean
[rounds]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Rounds.lean
[fail]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Failures.lean
[calls]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Calls.lean
[read]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Read.lean
[release]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/LoopNaturality/Release.lean

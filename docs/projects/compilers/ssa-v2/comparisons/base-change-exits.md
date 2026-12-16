# Base S2 and S7 · Changing the exit of an equation

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Compare
`notes/lab-assertions.md` §§4, 6.1 (S2 and S7),
`notes/lab-assertions-theory.md` §§1.3, 1.8, 8.3 and
`lean/SSA/Ref/Sound.lean`. These new results use the original base rules.

**A region equation holds at any exit that types both sides.**
The exits need not be comparable. This gives an equation rule for active
read-only invariance and settles replacement for arbitrary typed callers of
two producers whose required fresh exit can be impossible to type.

| Question | [Public API in `SSA.BasePreservation.ChangeExits`][api] |
| --- | --- |
| Can a restrictive exit defeat an equation? | [`region`, `saturated_iff`][region] need both typings there. Compare at entirely permissive exits on the precondition extended by any frame. [`invariant`][region] takes a read-only grade on just one side. |
| S2 for every judgment | [`site_iff`, `weakening_iff`, `failure`][test] reduce the open case to equations on [live, callable sites](base-address-test.md) at **permissive exits** and **frame-closed inputs**. Still open in general. |
| S2 when replacement cannot be the last inference | [`substitute`, `embedded`, `call`, `obstruction`][caller] change the producer inside the actual caller typing. No intermediate label type or restriction on either caller proof is needed. |
| Live pointer from a coarse observation, or a location inhale with temporary allocation | [`observed_iff`, `generated_iff`][examples] give the original comparison **iff** both endpoints admit partial typings. Arbitrary parameters, frame, continuation and final exit. [The observation](base-coarse-observe.md) and [the inhale](base-inhale-new.md) each fail the last-inference test at a one-address caller. |
| S7, disjoint edits below sequential region constructors | [`Edit.apply`][edits] retains the mode, assertions and exact effect and proves the equation. [`parallel`][par] transports typings in both threads and the join if thread admissibility is preserved. |

Use `Std.model N` with decidable equality and infinitely many names,
and `HeapTypicality.effects N`. The first row allows arbitrary contracts
and user equations. Other rows fix the five original contracts and
empty equation table. All rows permit both changes of effect, active
invariance and nested replacement.

## What the edit can change

[`Edit`][defs] contracts five value β rules on arbitrary regions and expands
them for [embedded redexes](base-value-expansion.md). It also deletes an unused
name, replaces an empty-heap location inhale with generation, and substitutes
unit for a unit observation. Edits descend through both branches, value and
ghost binders, the receiving region of a stoup binding and action continuations.
They leave label syntax and nested parallel nodes alone.

* Open a unit label to reuse [record saturation][records]. Unit adds no
  names. After framing the comparison, restore the exit strengthened by
  read-only invariance using the two typings. This works even with active ghosts.
* The action congruence rule lacks the freshness premise of `opFresh`.
  At allocation, supply a comparison from the empty heap with permissive exits,
  stable under substitution. [`allocation`][caller] derives it from one ordinary
  postcondition typing per substitution at **any** exit, without a freshness test.
  [`stored`][examples] checks this for a cell containing a pointer.
* For S2, check the edited producer at the stronger fresh exit in total mode
  with nonblocking. Reapply replacement and use transitivity. If the edit
  reaches embedded code, [tightening](base-total-exits.md) supplies that check.
  A failing S2 site must resist **all** such edits.
* For a parallel head, use the [base grade and separation theorems](base-par-beta.md).
  On inhabited inputs only partial mode and the empty grade are possible.
  Composite equality can fail even for equal threads.

## Public client

```lean
import Silmaril.SSA.BasePreservation.ChangeExits.Thms

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation Escape

-- Any caller at one address, even if the frame or continuation uses it.
example (u : Parameters.Call (Coarse.code ℕ) [Addr]) {d e : Fx}
    (hl : Proven (u.site d e).left) (hr : Proven (u.site d e).right) :
    Proven (u.site d e).equation ∧
    ¬ Step (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ) Proven .replace (u.site d e).equation :=
  ⟨ChangeExits.observed_call u hl hr, Coarse.no_last u⟩

-- Remove the observation beneath allocation using the total producer typing.
example (G : Assn (model ℕ) []) :
    let L : LTyR (model ℕ) [] (.arr Coarse.Data) :=
      .arr _ (Standard.freshExit (Weakening.result ℕ)) .one
    Proven (.eqReg L (Coarse.issue ℕ []) (Weakening.code ℕ) (Assn.emp.and G)) := by
  intro L
  have h := (ChangeExits.observed.apply (toDer (Coarse.total (N := ℕ)))).2
  exact h.conseqEq (fun _ _ hw => hw.1)

#check ChangeExits.invariant
#check ChangeExits.parallel
#check ChangeExits.weakening_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.ChangeExits.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/ChangeExits/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/ChangeExits/Defs.lean
[records]: ../../../../../Silmaril/SSA/RecordSaturation/Thms.lean
[region]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Region.lean
[test]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Weakening.lean
[caller]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Caller.lean
[examples]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Observed.lean
[edits]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Context.lean
[par]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/ChangeExits/Parallel.lean

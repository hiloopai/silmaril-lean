# Same erased program, different lock table

[Neel Krishnaswami][notice] gives a counterexample to **R1** in
*ssa-v2*, `notes/concurrent/equations.md` §4.16 at
`e2daad67e2a247d5555905693012233c69055588`. The [Silmaril proofs][api]
check the example in the standard heap model. They also show why the
contextual result **R1′** holds on the very same inputs.

Start owning `a ↦ w ∗ b ↦ w`. One program makes a lock for the first
cell and returns the key. The other locks the second cell. Their common
exit type allows either full lock token paired with the other cell.
The [two terms][defs] erase to the same creation and return.

| Observation | Result |
| --- | --- |
| Refined typings | `typed` works in both modes at the same grade, even with an empty axiom table. `valid` gives semantic validity. |
| Scheduler in a typed context | `contextual` gives equal outcomes and fault freedom for both sides under standard action contracts, effects and refined axioms. The context can use either effect transfer. |
| Annotated pool | `different` refutes equality. The final lock table contains the formula and the deposited part. The other program cannot produce that table under any choice of fresh key. |
| Outer refined equation | `no_equation` excludes every derivation under `CRuleD16.NoDet`, which excludes determinism and unmeasured fix uniformity. The semantic separation needs neither rule restriction. |

For a different model, use [`Table.formula_eq`][table]. Start with no
tokens and a split that can supply a precise deposit. An actual run
finishes beside the empty stationary frame, even with arbitrary finite
name reservations. Every such finish leaves a single registered formula.
One-sided pool inclusion already forces the other formula to be
**literally equal**, even if the two formulas have the same meaning.

## Public client

Build with `lake --wfail build +Silmaril.SSA.LockAnnotations.Thms`.
Save the example as `Client.lean` and run `lake env lean Client.lean`.

```lean
import Silmaril.SSA.LockAnnotations.Thms

open SSA SSA.Ref SSA.LockAnnotations

example : (program (A := ℕ) false).er = (program (A := ℕ) true).er ∧
    ¬ PoolEqAt9BA (program (A := ℕ) false) (program true) entry :=
  ⟨erased, different⟩

example : ¬ TEqAt9BA target (program (A := ℕ) false) (program true) entry :=
  fun h => different (TEqAt9BA.poolEqAt SSA.Std.equivariantD16
    SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 h)

#check typed (A := ℕ) (Ax := fun _ _ _ _ => False) .tot true
#check contextual (A := ℕ) (fun _ _ => True)
```

This client uses the concurrent terms at `9ba67f0` and the [literal
erasure theorem][erase] at `59941fd`. No axiom for erased equations
is needed. The later source's `Conc/EraseSound.lean` extends R1′ to
derivably equal erasures if every erased axiom translates to a λ_lab
equation. Its conclusion still concerns scheduler observations.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/LockAnnotations/Thms.lean
[defs]: ../../../../Silmaril/SSA/LockAnnotations/Defs.lean
[table]: ../../../../Silmaril/SSA/LockAnnotations/Table/Thms.lean
[erase]: ../../../../Silmaril/SSA/Krishnaswami599/Conc/EraseLayers/Thms.lean

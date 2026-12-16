# What can compare-and-swap return?

In [Neel Krishnaswami’s][notice] *ssa-v2*, a successful compare-and-swap
(CAS) extends a consecutive history at its last message. A mismatch can
return **an older value and a newer view** even when the last value matches.
These are possible outcomes of the same action in the same state.

See the [atomic stage and its Sail word comparison](cas-stage.md),
[what changes when a program ignores the reply](cas-discard.md)
and the [guide to shared ownership and program equality at bed92cca](dec16-latest.md).

The [machine][act] faults at a missing location or when the caller's view
at that location predates the first message. Otherwise a readable message
is one at or above the view timestamp, or the last message. The two
[Silmaril equivalences][api] give sufficient as well as necessary
conditions on actual machine steps.

| Reply | Which message? | Resulting memory and view |
| --- | --- | --- |
| `Sum.inl b` · mismatch | Any readable message with value `b ≠ expected`. No consecutiveness premise. | Same memory. Join the incoming view with the message's published view. |
| `Sum.inr .unit` · success | On a consecutive history, the last message must equal the expected value. | Append the desired value at the next timestamp. Publish and return the join of the incoming view, the last publication and the new timestamp at this location. |

The timestamp of the new **message** is exactly the successor. The timestamp
in the returned **view** is a maximum. The [chain proof][chain] explains why
the successor slot is unavailable at every earlier message. In particular,
two consecutive successes at one location with the same expected value
require the first update to have written that value back. This guarantees
order at that location. It gives no global order across locations.

## A stale mismatch that acquires an update

Start with 0 at time 1. A writer changes 0 to 1, then 1 to 2. An observer
still at time 1 tries to change 2 to 3. It can see 1 and advance its view
without writing, or see 2 and succeed. The theorem below constructs the
writer steps and both observer alternatives. It makes no claim that every
observer sees both, or that a particular protocol admits all these steps.

Build with `lake --wfail build +Silmaril.SSA.CASOutcomes.Thms`. Save the
following as `Client.lean` and run `lake env lean Client.lean`.

```lean
import Silmaril.SSA.CASOutcomes.Thms

open SSA SSA.RAV SSA.CASOutcomes
#check mismatch_iff
#check success_iff

example (l : ℕ) :
    ∃ m V V₁ m₁ V₂ m₂ U V₃ m₃,
      Step l (.num 0) (.num 1) V m (.inr .unit) V₁ m₁ ∧
      Step l (.num 1) (.num 2) V₁ m₁ (.inr .unit) V₂ m₂ ∧
      Step l (.num 2) (.num 3) V m₂ (.inl (.num 1)) U m₂ ∧ V.ts l < U.ts l ∧
      Step l (.num 2) (.num 3) V m₂ (.inr .unit) V₃ m₃ := by
  let V := RA.View.pt l 1
  let h := Hist.one 1 Nat.zero_lt_one (Val.num 0, V)
  let m : Mem ℕ := FMap.single l ⟨h⟩
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self ..
  refine ⟨m, V, ?_⟩
  simpa only [h, Hist.lastVal_one] using
    stale_or_success (w' := .num 3) (V := V) e (Hist.chain_one 1 Nat.zero_lt_one _)
      (by simp [V, h]) (show Val.num 1 ≠ Val.num 2 by simp)
```

Source reference · `notes/concurrent/ra/cas.md` §§1.2–2 and 5.4 at
`e2daad67e2a247d5555905693012233c69055588`. The source files
`RA/Atomic/{Act,Hist,Chain}.lean` are identical at `9ba67f0`,
so the example uses that stable port. The effect of a failed CAS on
future observations is why unchanged memory alone cannot justify
discarding the operation as read-only.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[act]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Act/Defs.lean
[chain]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Chain/Thms.lean
[api]: ../../../../Silmaril/SSA/CASOutcomes/Thms.lean
